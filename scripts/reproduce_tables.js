#!/usr/bin/env node
'use strict';

/**
 * Exact reproduction of Tables 3, 4, and 5, discrete-divisor unconditional audit,
 * Corollary 4.4 CP3-240 precomputation metrics, and Section 7.2 live BLS12-184 constants:
 *   - Identical 64-bit hardware multiplication model across every column (zero omitted operations):
 *       * Radix-4 Shoup/Harvey NTT (~0.75-0.94 N*log2(N) full 64x64->128 muls via 3/8 N*log2(N) modular muls,
 *         conservatively modeled as N*log2(N) full 64-bit muls per length-N NTT)
 *       * Exact 3-smooth Rader costs for every prime outer factor > 5 (Rader-6, Rader-12, Rader-36,
 *         padded Rader-48 for p=23, padded Rader-384 for p=179; plus direct radix-5/Winograd-5 for factor 5), explicit twist muls (+2/elem),
 *         modular folding mod Y^{n2}-root (+2/elem), and size-k channel DFT/IDFT (+log2(k)/elem)
 *       * 2*w^2 + w 64-bit muls per w-limb CIOS Montgomery F_p-mul (w = ceil(log2(p)/64))
 *       * Explicit-CRT reconstruction t*(w + 2) 64-bit muls with >=2-bit RNS margin above L*d*(p-1)^2/2
 *         (charging exact 4*M_H streaming CRT on Botrel's 2-step overlap-add remainder reduction)
 *       * Signed-digit fixed-base comb leaf generation (20-bit on k=3, signed 22-bit on even-k via
 *         free x^{-1} = sigma^{k/2}(x), 4-way r^{1/4} comb on >=160-bit curves) credited identically
 *         to BOTH Botrel and our method, PLUS sharpened tower-to-normal basis conversion charged ONLY
 *         to our method (9 Fp-muls for k=3; 14 Fp-muls via sharpened Kummer sigma^2-eigenbasis for k=12;
 *         44 Fp-muls via sharpened Kummer sigma^2-eigenbasis for k=24)
 *       * Maximally generous Botrel baseline: credited with u_A = 1 logarithmic-derivative identity
 *         AND our identical Comb-Powered Frobenius Direct Torsor-BSGS F_max budget unconditionally
 *         (explicitly charging w^1-pivot Canon_Gal = 6/23/53 Fp-muls per BSGS step), PLUS sensitivity
 *         checks for heuristic shared-denominator D_B = D_A (v_B = v_A) and smooth-d wrap-around (12 NTTs)
 *   - Ours L=1 (Table 3) uses TRUE Las Vegas expected stopping work of edge-by-edge online tile
 *     growth (eliminating fixed-batch pi/4 one-shot bias) accounting for universal even-d mirror involutions
 *   - Ours Unconditional (Theorem 4.2) enforces exact R^2*(R-1)^2 >= 2*mu_0*N_C/d^2 (asserted mu >= mu_0),
 *     Comb-Powered Frobenius Direct Torsor-BSGS F_max (including w^1-pivot Canon_Gal), and 128-bit lazy GEMM
 *   - Physically consistent dual-schedule Table 4 with 3-level in-HBM splits (< 10 GB total GPU HBM
 *     including exact 2-base top-window combs: 6.21, 8.61, 9.21 GB), BOTH Schedule I (Disjoint) AND
 *     Schedule II (Online K_{1,S} / C_4-free 1-Slot Rolling Zig-Zag P_inf via prime-by-prime slot eviction
 *     cutting NVMe to 149.5 / 319.2 TB with zero extra I/O) evaluated at 100% Las Vegas expected stopping time,
 *     plus transparent CP3-240 Freeze-and-Stream I/O accounting (<16 GB vs 192 GB host RAM) and Corollary 4.4
 *     CP3-240 curve-only precomputation metrics
 *   - Section 7.2 / Table 5 analytical constants for the live BLS12-184 campaign (CAND_730B_P20).
 */

const assert = require('assert');
const { bitLenFloat, exactTwoBaseCombGB } = require('./lib/math');
const { CURVES, APPENDIX_A_SETS, CPU_BLS184_SET } = require('./lib/curves_data');

function basisConvFpMuls(k) {
  // Sharpened Proposition 3.3: 9 (k=3), 14 (k=12 sparse xi), 44 (k=24 sharpened Kummer)
  return k === 3 ? 9 : (k === 12 ? 14 : 44);
}

function canonGalFpMuls(k) {
  // Lemma 3.9 w^1-pivot exact unconditional Canon_Gal cost (reusing winning w^1 coordinate; 0 muls heuristically via trace c_{0,0})
  return k === 3 ? 6 : (k === 12 ? 23 : 53);
}

function combFpMulsPerLeaf(k, rIntBits) {
  const mulCostFp = k === 3 ? 6 : (k === 12 ? 54 : 162);
  if (rIntBits >= 160) return 3 * mulCostFp; // 4-way r^{1/4} comb
  const winBits = k === 3 ? 20 : 22;
  return (Math.ceil(rIntBits / winBits) - 1) * mulCostFp;
}

function combStepFpMuls(k, rIntBits) {
  const mulCostFp = k === 3 ? 6 : (k === 12 ? 54 : 162);
  return 2 * combFpMulsPerLeaf(k, rIntBits) + mulCostFp + canonGalFpMuls(k);
}

function raderMulsPerEl(p, convLen) {
  // Cyclic or padded Rader for prime p using length-convLen 3-smooth NTT + twist (2 muls/elem)
  return (2 * convLen * Math.log2(convLen) + 2 * convLen) / p + 2;
}

// Shared monotone smallest-valid-L_BSGS search & zero-omission Theorem 4.2 cost evaluator
// (used identically by both Table 3 continuous optimization and the discrete-divisor audit).
function evalUncondLAndCost({ dVal, dLog, k, pBits, wLimbs, mulsPerFp, leafFp, combStepFp, R, exactCeilGemm = false }) {
  const rho = (dLog + 1) / (2 * pBits);
  const Mtiles = R * R;
  const E = Mtiles * dVal;
  const nVal = dVal / k;
  const verCostFp = 2 * Math.sqrt(nVal) * combStepFp;
  let L_bsgs = 1;
  let tCRT;
  while (true) {
    tCRT = Math.ceil((2 * pBits + dLog + Math.log2(L_bsgs) + 1) / 62);
    const oneX_64 = (2.02 * dVal * Math.log2(2.02 * nVal) + dVal * (2 + Math.log2(k))) * tCRT;
    const gemmFactor = exactCeilGemm ? (L_bsgs + 2 * Math.ceil(L_bsgs / 16)) : (L_bsgs * 1.125);
    const gemm64 = Mtiles * gemmFactor * 2.02 * dVal * tCRT;
    const workFFT_Fp = ((2 * R * L_bsgs + Mtiles) * oneX_64 + gemm64) / mulsPerFp;
    const FmaxBSGS = Math.max(1, workFFT_Fp / (4 * verCostFp));
    if (L_bsgs * (-Math.log2(rho)) >= (2 * Math.log2(E) - 1 - Math.log2(FmaxBSGS)) - 1e-12) break;
    L_bsgs++;
  }
  const oneX_64 = (2.02 * dVal * Math.log2(2.02 * nVal) + dVal * (2 + Math.log2(k))) * tCRT;
  const gemmFactor = exactCeilGemm ? (L_bsgs + 2 * Math.ceil(L_bsgs / 16)) : (L_bsgs * 1.125);
  const gemm64 = Mtiles * gemmFactor * 2.02 * dVal * tCRT;
  const tot_64 =
    (2 * R * L_bsgs + Mtiles) * oneX_64 +
    gemm64 +
    Mtiles * dVal * tCRT * 2 + // explicit modular folding mod Y^{n2} - root
    Mtiles * dVal * tCRT * (wLimbs + 2) +
    2 * R * L_bsgs * nVal * leafFp * mulsPerFp;
  return { fpEq: Math.log2(tot_64 / mulsPerFp), L_bsgs, oneCh: Math.log2(16 * 2.02 * nVal) };
}

function buildPG2(q) {
  const pts = [];
  for (let a = 0; a < q; a++) for (let b = 0; b < q; b++) pts.push([1, a, b]);
  for (let b = 0; b < q; b++) pts.push([0, 1, b]);
  pts.push([0, 0, 1]);
  const N = pts.length;
  const edges = [];
  const adj = Array.from({ length: N }, () => new Set());
  for (let i = 0; i < N; i++) {
    for (let j = 0; j < N; j++) {
      if ((pts[i][0] * pts[j][0] + pts[i][1] * pts[j][1] + pts[i][2] * pts[j][2]) % q === 0) {
        edges.push([i, j]);
        adj[i].add(j);
      }
    }
  }
  for (let i1 = 0; i1 < N; i1++) {
    for (let i2 = i1 + 1; i2 < N; i2++) {
      let common = 0;
      for (const v of adj[i1]) if (adj[i2].has(v)) common++;
      assert(common <= 1, `PG(2,${q}) C_4 violation`);
    }
  }
  return { N, edges };
}

function buildShellKRR(maxShell = 15) {
  const es = [];
  for (let s = 0; s < maxShell; s++) {
    es.push([s, s]);
    for (let i = 0; i < s; i++) { es.push([i, s]); es.push([s, i]); }
  }
  return es;
}

function buildColByColK(R, maxCols = 40) {
  const es = [];
  for (let v = 0; v < maxCols; v++) for (let u = 0; u < R; u++) es.push([u, v]);
  return es;
}

function buildZigZagPath(maxEdges = 160) {
  // C_4-free Zig-Zag Path P_inf: (0,0), (1,0), (1,1), (2,1), (2,2), ...
  // Guarantees AT MOST 2 live cached vertices (1 previous + 1 current) with zero C_4s!
  const es = [];
  for (let m = 0; m < maxEdges; m++) es.push([Math.floor((m + 1) / 2), Math.floor(m / 2)]);
  return es;
}

function buildColByColC6Blocks(blocks = 25) {
  // Column-by-column C_6 ordering: col 0 -> (0,0),(2,0); col 1 -> (0,1),(1,1); col 2 -> (1,2),(2,2)
  // Guarantees AT MOST 2 live cached rows at any moment while keeping zero C_4s!
  const es = [];
  for (let b = 0; b < blocks; b++) {
    const o = 3 * b;
    es.push([o, o], [o + 2, o], [o, o + 1], [o + 1, o + 1], [o + 1, o + 2], [o + 2, o + 2]);
  }
  return es;
}

function buildDisjointPG2Blocks(q, blocks = 10) {
  const pg = buildPG2(q);
  const rem = pg.edges.slice();
  const seenU = new Set(), seenV = new Set();
  const ordered = [];
  ordered.push(rem.shift());
  seenU.add(ordered[0][0]); seenV.add(ordered[0][1]);
  while (rem.length > 0) {
    let bestIdx = 0, bestCost = 999;
    for (let i = 0; i < rem.length; i++) {
      const [u, v] = rem[i];
      const cost = (seenU.has(u) ? 0 : 1) + (seenV.has(v) ? 0 : 1);
      if (cost < bestCost) { bestCost = cost; bestIdx = i; if (cost === 0) break; }
    }
    const e = rem.splice(bestIdx, 1)[0];
    seenU.add(e[0]); seenV.add(e[1]);
    ordered.push(e);
  }
  const es = [];
  for (let b = 0; b < blocks; b++) {
    const o = b * pg.N;
    for (const [u, v] of ordered) es.push([o + u, o + v]);
  }
  return es;
}

function computePrefixStats(edges, isOdd) {
  const seenU = new Set(), seenV = new Set();
  const degU = new Map(), degV = new Map(), adj = new Map();
  const stepF = [];
  const deffs = [0];
  let numC4 = 0, P2 = 0;
  for (let m = 0; m < edges.length; m++) {
    const [u, v] = edges[m];
    let fNew = 0;
    if (!seenU.has(u)) { seenU.add(u); fNew++; }
    if (!seenV.has(v)) { seenV.add(v); fNew++; }
    stepF.push(fNew);
    const du = degU.get(u) || 0, dv = degV.get(v) || 0;
    P2 += du + dv;
    if (!adj.has(u)) adj.set(u, new Set());
    for (const [u2, vs] of adj.entries()) {
      if (u2 !== u && vs.has(v)) {
        for (const v2 of adj.get(u)) if (vs.has(v2)) numC4++;
      }
    }
    adj.get(u).add(v);
    degU.set(u, du + 1); degV.set(v, dv + 1);
    const M = m + 1;
    const Ddisj = (M * (M - 1)) / 2 - P2;
    const Deff = isOdd ? (M * M) / 2 : (Ddisj - numC4) + 0.5 * P2 + 0.25 * M;
    deffs.push(Deff);
  }
  return { stepF, deffs, totalC4: numC4 };
}

function evalOnlineExpectedCounts(prefix, pairsNeed) {
  let eF = 0, eM = 0, eScanRead = 0;
  for (let m = 0; m < prefix.stepF.length; m++) {
    const surv = Math.exp(-prefix.deffs[m] / pairsNeed);
    if (surv < 1e-12) break;
    eF += prefix.stepF[m] * surv;
    eM += surv;
    // Exact incremental per-tile online scan reads: after writing tile m, scanning against prior m tiles reads (m+1) tiles
    eScanRead += (m + 1) * surv;
  }
  assert(Math.exp(-prefix.deffs[prefix.stepF.length] / pairsNeed) < 1e-6, 'Online edge sequence too short for tail convergence');
  return { eF, eM, eScanRead };
}

function reproduceTable3() {
  console.log('=== 3. REPRODUCTION OF TABLE 3 (EXACT ONLINE STOPPING L=1 & FAIR UNCONDITIONAL, ZERO OMITTED OPS) ===');
  console.log('Curve      | Bot L=1 | Ours L=1 (Online / E[M] / leaf% / 1ch) | Gain  | Bot Unc (L)  | Ours Unc (L_B / 1ch)   | Unc Gain / algDRAM');
  console.log('-----------+---------+----------------------------------------+-------+--------------+------------------------+-------------------');

  const oddPlans = [
    { name: 'Grow K_{R,R}', ...computePrefixStats(buildShellKRR(15), true) },
  ];
  const evenPlans = [
    { name: 'Grow K_{R,R}', ...computePrefixStats(buildShellKRR(15), false) },
    { name: 'Grow C_6', ...computePrefixStats(buildColByColC6Blocks(30), false) },
    { name: 'Grow PG(2,2)', ...computePrefixStats(buildDisjointPG2Blocks(2, 10), false) },
  ];
  assert.strictEqual(evenPlans[1].totalC4, 0, 'C_6 blocks must be C_4-free');
  assert.strictEqual(evenPlans[2].totalC4, 0, 'PG(2,2) blocks must be C_4-free');

  const expectedTable3 = {
    'cp3-240':   { botH: 48.40, ourH: 46.05, gainH: 5.10, eM: 9.7,  botU: 50.30, botL: 16, ourU: 49.14, ourL: 17, gainU: 2.23, algU: 254,   oneChH: 40.7, oneChU: 37.3 },
    'bls12-184': { botH: 50.84, ourH: 48.82, gainH: 4.07, eM: 10.4, botU: 52.85, botL: 20, ourU: 52.15, ourL: 20, gainU: 1.61, algU: 978,   oneChH: 40.8, oneChU: 36.9 },
    'bn-128':    { botH: 52.67, ourH: 50.50, gainH: 4.50, eM: 8.7,  botU: 54.76, botL: 24, ourU: 54.05, ourL: 25, gainU: 1.64, algU: 576,   oneChH: 42.2, oneChU: 38.4 },
    'bls12-256': { botH: 67.29, ourH: 64.91, gainH: 5.23, eM: 7.9,  botU: 69.42, botL: 27, ourU: 68.54, ourL: 28, gainU: 1.84, algU: 1125,  oneChH: 57.2, oneChU: 53.1 },
    'bn254':     { botH: 95.38, ourH: 92.71, gainH: 6.37, eM: 7.1,  botU: 97.76, botL: 48, ourU: 96.89, ourL: 49, gainU: 1.82, algU: 1716,  oneChH: 84.6, oneChU: 79.7 },
    'bls12-381': { botH: 95.19, ourH: 92.60, gainH: 6.02, eM: 7.9,  botU: 97.48, botL: 40, ourU: 96.61, ourL: 41, gainU: 1.83, algU: 2418,  oneChH: 84.9, oneChU: 80.2 },
    'bls24-509': { botH: 146.83, ourH: 144.04, gainH: 6.91, eM: 8.4, botU: 149.37, botL: 70, ourU: 148.62, ourL: 71, gainU: 1.68, algU: 12026, oneChH: 134.9, oneChU: 129.2 },
  };

  // Integer-indexed two-stage coarse (0.05) -> fine (0.001) continuous sweep (zero cumulative float drift)
  const sweepCoarseFine = (lo, hi, evalFn, coarseStep = 0.05, fineStep = 0.001, halfWin = 0.10) => {
    const nCoarse = Math.floor((hi - lo) / coarseStep);
    let best = { fpEq: Infinity, dLog: lo };
    for (let i = 0; i <= nCoarse; i++) {
      const dLog = lo + i * coarseStep;
      const cand = evalFn(dLog);
      if (cand && cand.fpEq < best.fpEq) best = cand;
    }
    const fLo = Math.max(lo, best.dLog - halfWin);
    const fHi = Math.min(hi, best.dLog + halfWin);
    const nFine = Math.round((fHi - fLo) / fineStep);
    for (let i = 0; i <= nFine; i++) {
      const dLog = fLo + i * fineStep;
      const cand = evalFn(dLog);
      if (cand && cand.fpEq < best.fpEq) best = cand;
    }
    return best;
  };

  const contBenchOut = {};
  for (const c of CURVES) {
    const pBits = bitLenFloat(c.p), rBits = bitLenFloat(c.r);
    const pIntBits = c.p.toString(2).length, rIntBits = c.r.toString(2).length;
    const wLimbs = Math.ceil(pIntBits / 64), pBytes = wLimbs * 8;
    const mulsPerFp = 2 * wLimbs * wLimbs + wLimbs;
    const combFp = combFpMulsPerLeaf(c.k, rIntBits);
    const basisFp = basisConvFpMuls(c.k);
    const leafFp = combFp + basisFp;
    const combStepFp = combStepFpMuls(c.k, rIntBits);
    // Odd k allows selecting an odd divisor d (immune to even-d mirror loss); even k forces even d since k | d.
    const odd = (c.k % 2) === 1;

    // Maximally generous Botrel baseline: u_A=1 derivative identity, signed combs, Comb-Frob BSGS F_max, exact 4*M streaming CRT
    // PLUS heuristic sensitivity checks: smooth-d wrap-around (12 NTTs), shared denominator D_B = D_A (v_B = v_A), and both combined!
    const evalBotH = (dLog, variant) => {
      const NClog = rBits - dLog;
      const rho = (dLog + 1) / (2 * pBits);
      if (rho >= 1) return null;
      const dVal = Math.pow(2, dLog);
      const tH = Math.ceil((2 * pBits + dLog + 1) / 62);
      const M_H = Math.sqrt(Math.PI / 4) * Math.pow(2, 0.5 * NClog);
      const sharedD = (variant === 'sh' || variant === 'sh12');
      const wrap12 = (variant === 'h12' || variant === 'sh12');
      const base = sharedD
        ? (3.0 * dVal * dLog * dLog * tH + 2.0 * dVal * dLog * tH * (wLimbs + 2) + 4.0 * M_H * tH * (wLimbs + 2) + 2.0 * (dVal / c.k) * combFp * mulsPerFp)
        : (4.5 * dVal * dLog * dLog * tH + 3.0 * dVal * dLog * tH * (wLimbs + 2) + 4.0 * M_H * tH * (wLimbs + 2) + 3.0 * (dVal / c.k) * combFp * mulsPerFp);
      const tot64 = base + (wrap12 ? 12.0 : 16.0) * M_H * (dLog + 1) * tH;
      return { fpEq: Math.log2(tot64 / mulsPerFp), dLog, algDramTB: (6 * dVal * pBytes) / 1e12 };
    };
    const botH = sweepCoarseFine(12, rBits * 0.44, (x) => evalBotH(x, 'h'));
    const botH12 = sweepCoarseFine(12, rBits * 0.44, (x) => evalBotH(x, 'h12'));
    const botSh = sweepCoarseFine(12, rBits * 0.44, (x) => evalBotH(x, 'sh'));
    const botSh12 = sweepCoarseFine(12, rBits * 0.44, (x) => evalBotH(x, 'sh12'));

    const botU = sweepCoarseFine(12, rBits * 0.44, (dLog) => {
      const NClog = rBits - dLog;
      const rho = (dLog + 1) / (2 * pBits);
      if (rho >= 1) return null;
      const dVal = Math.pow(2, dLog);
      const M_U = Math.pow(2, 0.5 * (NClog + 1));
      const verCostFp = 2 * Math.sqrt(dVal / c.k) * combStepFp;
      // Exact monotone search for the smallest integer L_B >= 1 strictly satisfying (M_U^2)*rho^L_B <= Fmax(L_B)
      let L_B = 1;
      let tU;
      while (true) {
        const D_B = L_B * dVal, D_B_log = Math.log2(D_B);
        tU = Math.ceil((2 * pBits + D_B_log + 1) / 62);
        const treeA = 1.5 * D_B * dLog * dLog * tU + 3.0 * D_B * (D_B_log * D_B_log - dLog * dLog) * tU;
        const treeB = 3.0 * D_B * D_B_log * D_B_log * tU;
        const wFFT_Fp = (treeA + treeB + 16.0 * M_U * (D_B_log + 1) * tU) / mulsPerFp;
        const Fmax = Math.max(1, wFFT_Fp / (4 * verCostFp));
        if (L_B * (-Math.log2(rho)) >= (NClog + 1 - Math.log2(Fmax)) - 1e-12) break;
        L_B++;
      }
      const D_B = L_B * dVal, D_B_log = Math.log2(D_B);
      const treeA = 1.5 * D_B * dLog * dLog * tU + 3.0 * D_B * (D_B_log * D_B_log - dLog * dLog) * tU;
      const treeB = 3.0 * D_B * D_B_log * D_B_log * tU;
      const crtTree = (1.0 * D_B * dLog + 2.0 * D_B * (D_B_log - dLog) + 2.0 * D_B * D_B_log) * tU * (wLimbs + 2);
      const totU_64 =
        treeA + treeB + crtTree +
        16.0 * M_U * (D_B_log + 1) * tU + 4.0 * M_U * tU * (wLimbs + 2) +
        3.0 * (D_B / c.k) * combFp * mulsPerFp;
      return { fpEq: Math.log2(totU_64 / mulsPerFp), dLog, algDram: Math.log2(6 * D_B * pBytes), algDramTB: (6 * D_B * pBytes) / 1e12, L: L_B };
    });

    // Ours L=1: Exact Las Vegas expected stopping work of edge-by-edge online tile growth!
    const plans = odd ? oddPlans : evenPlans;
    let ourH = { fpEq: Infinity };
    for (const plan of plans) {
      const cand = sweepCoarseFine(rBits / 3 - 4.0, rBits / 3 + 1.5, (dLog) => {
        const dVal = Math.pow(2, dLog);
        const pairsNeed = Math.pow(2, rBits - 3 * dLog);
        if (Math.exp(-plan.deffs[plan.stepF.length] / pairsNeed) > 1e-6) return null;
        const { eF, eM } = evalOnlineExpectedCounts(plan, pairsNeed);
        const nVal = dVal / c.k;
        const tCRT = Math.ceil((2 * pBits + dLog + 1) / 62);
        // Full transform: length-2.02n NTT + twist (+2 muls/elem) + size-k DFT (+log2 k muls/elem)
        const oneX_64 = (2.02 * dVal * Math.log2(2.02 * nVal) + dVal * (2 + Math.log2(c.k))) * tCRT;
        const leaf_64 = eF * nVal * leafFp * mulsPerFp;
        const tot_64 =
          (eF + eM) * oneX_64 +
          eM * (2.02 * dVal) * tCRT * 2 +
          eM * dVal * tCRT * 2 + // explicit modular folding mod Y^{n2} - root
          eM * dVal * tCRT * (wLimbs + 2) +
          leaf_64;
        return { fpEq: Math.log2(tot_64 / mulsPerFp), dLog, name: plan.name, eF, eM, oneCh: Math.log2(16 * 2.02 * nVal), leafPct: (100 * leaf_64) / tot_64 };
      }, 0.02, 0.001, 0.06);
      if (cand.fpEq < ourH.fpEq) ourH = cand;
    }

    // Ours Unconditional (Theorem 4.2): exact R^2(R-1)^2, Comb-Frobenius BSGS F_max, 128-bit lazy GEMM, full DFT/twist/basis
    const evalOurU = (dLog, exactCeilGemm) => {
      const rho = (dLog + 1) / (2 * pBits);
      if (rho >= 1) return null;
      const dVal = Math.pow(2, dLog);
      const mult = odd ? 4 : 8;
      const rhsSqrt = Math.sqrt(mult * Math.pow(2, rBits - 3 * dLog));
      const R = Math.max(2, (1 + Math.sqrt(1 + 4 * rhsSqrt)) / 2);
      const { fpEq, L_bsgs, oneCh } = evalUncondLAndCost({
        dVal, dLog, k: c.k, pBits, wLimbs, mulsPerFp, leafFp, combStepFp, R, exactCeilGemm,
      });
      return { fpEq, dLog, L: L_bsgs, oneCh };
    };
    const ourU = sweepCoarseFine(12, rBits * 0.42, (x) => evalOurU(x, false));
    {
      const ourUCeil = sweepCoarseFine(12, rBits * 0.42, (x) => evalOurU(x, true));
      const ceilShift = ourUCeil.fpEq - ourU.fpEq;
      assert(ceilShift >= 0 && ceilShift <= 0.019, `${c.id} exact ceil(L/16) GEMM shift ${ceilShift.toFixed(4)} > 0.019b`);
    }

    const gainH = Math.pow(2, botH.fpEq - ourH.fpEq);
    const gainH12 = Math.pow(2, botH12.fpEq - ourH.fpEq);
    const gainSh = Math.pow(2, botSh.fpEq - ourH.fpEq);
    const gainSh12 = Math.pow(2, botSh12.fpEq - ourH.fpEq);
    const gainU = Math.pow(2, botU.fpEq - ourU.fpEq);
    const algDramDropU = Math.round(Math.pow(2, botU.algDram - ourU.oneCh));

    const exp = expectedTable3[c.id];
    assert.strictEqual(ourH.name, 'Grow K_{R,R}', `${c.id} unexpected best online plan ${ourH.name}`);
    assert(Math.abs(botH.fpEq - exp.botH) < 0.015, `${c.id} botH ${botH.fpEq}`);
    assert(Math.abs(ourH.fpEq - exp.ourH) < 0.015, `${c.id} ourH ${ourH.fpEq}`);
    assert(Math.abs(gainH - exp.gainH) < 0.02, `${c.id} gainH ${gainH}`);
    assert(gainH12 >= 3.35 && gainH12 <= 5.75, `${c.id} smooth-d wrap gain ${gainH12}`);
    assert(gainSh >= 3.59 && gainSh <= 6.07, `${c.id} shared-D gain ${gainSh}`);
    assert(gainSh12 >= 2.96 && gainSh12 <= 5.02, `${c.id} shared-D+wrap12 gain ${gainSh12}`);
    assert(ourH.leafPct >= 11.5 && ourH.leafPct <= 25.5, `${c.id} leafPct ${ourH.leafPct}`);
    assert(Math.abs(ourH.eM - exp.eM) < 0.1, `${c.id} eM ${ourH.eM}`);
    assert(Math.abs(ourH.oneCh - exp.oneChH) < 0.1, `${c.id} oneChH ${ourH.oneCh}`);
    assert(Math.abs(botU.fpEq - exp.botU) < 0.015, `${c.id} botU ${botU.fpEq}`);
    assert.strictEqual(botU.L, exp.botL, `${c.id} botL ${botU.L}`);
    assert(Math.abs(ourU.fpEq - exp.ourU) < 0.015, `${c.id} ourU ${ourU.fpEq}`);
    assert.strictEqual(ourU.L, exp.ourL, `${c.id} ourL ${ourU.L}`);
    assert(Math.abs(ourU.oneCh - exp.oneChU) < 0.1, `${c.id} oneChU ${ourU.oneCh}`);
    assert(Math.abs(gainU - exp.gainU) < 0.02, `${c.id} gainU ${gainU}`);
    assert(Math.abs(algDramDropU - exp.algU) <= 2, `${c.id} algDRAM ${algDramDropU} vs ${exp.algU}`);
    if (c.id === 'cp3-240') {
      assert(Math.abs(botH.algDramTB - 13.03) < 0.1 && Math.abs(botU.algDramTB - 42.07) < 0.1, `cp3-240 Botrel DRAM ${botH.algDramTB}/${botU.algDramTB}`);
    } else if (c.id === 'bls12-184') {
      assert(Math.abs(botH.algDramTB - 36.45) < 0.1 && Math.abs(botU.algDramTB - 126.65) < 0.1, `bls12-184 Botrel DRAM ${botH.algDramTB}/${botU.algDramTB}`);
    } else if (c.id === 'bn-128') {
      assert(Math.abs(botH.algDramTB - 55.67) < 0.1 && Math.abs(botU.algDramTB - 204.90) < 0.1, `bn-128 Botrel DRAM ${botH.algDramTB}/${botU.algDramTB}`);
    }
    contBenchOut[c.id] = { fpEq: ourU.fpEq, dLog: ourU.dLog };

    console.log(
      `${c.id.padEnd(10)} | 2^${botH.fpEq.toFixed(2)} | 2^${ourH.fpEq.toFixed(2)} (${ourH.name}/${ourH.eM.toFixed(1).padStart(4)}/${ourH.leafPct.toFixed(0).padStart(2)}%/2^${ourH.oneCh.toFixed(1)}B) | ${gainH.toFixed(2)}x | 2^${botU.fpEq.toFixed(2)} (${String(botU.L).padStart(2)}) | 2^${ourU.fpEq.toFixed(2)} (${String(ourU.L).padStart(2)} / 2^${ourU.oneCh.toFixed(1)}B) | ${gainU.toFixed(2)}x / ${algDramDropU.toLocaleString('en-US')}x (shD:${gainSh.toFixed(2)}x, shD+w12:${gainSh12.toFixed(2)}x)`
    );
  }
  // Verify Lemma 3.9 BSGS speedups (explicitly charging w^1-pivot Canon_Gal = 6/23/53 Fp-muls per step!)
  // against BOTH plain 4-bit wNAF AND Galbraith-Scott (2008) phi(k)-dim Frobenius-decomposed 4-bit wNAF:
  //   - Chung-Hasan SQR3 (k=3): 5 F_p-ops (2S + 3M)
  //   - Karabina (2013) compressed cyclotomic squaring: 12 F_p-muls (k=12: 2 F_{p^4}-sqr = 4 F_{p^2}-mul / 6 F_{p^2}-sqr); 36 F_p-muls (k=24)
  //   - Granger-Scott (2010) uncompressed cyclotomic squaring: 18 F_p-muls (k=12: 3 F_{p^4}-sqr = 6 F_{p^2}-mul / 9 F_{p^2}-sqr); 54 F_p-muls (k=24)
  const expectedBsgsKar = {
    'cp3-240': 17.5, 'bls12-184': 15.8, 'bn-128': 16.3,
    'bls12-256': 33.8, 'bn254': 49.9, 'bls12-381': 50.2, 'bls24-509': 115.2,
  };
  const expectedBsgsGS = {
    'cp3-240': 17.5, 'bls12-184': 20.0, 'bn-128': 20.5,
    'bls12-256': 42.7, 'bn254': 63.1, 'bls12-381': 63.4, 'bls24-509': 145.5,
  };
  const expectedBsgsFrobKar = {
    'cp3-240': 10.9, 'bls12-184': 10.5, 'bn-128': 10.7,
    'bls12-256': 21.9, 'bn254': 31.6, 'bls12-381': 31.8, 'bls24-509': 64.2,
  };
  const bsgsKar = {}, bsgsGS = {}, bsgsFrob = {}, bsgsCombOnly = {};
  for (const c of CURVES) {
    const rb = bitLenFloat(c.r);
    const rIntBits = c.r.toString(2).length;
    const mulFp = c.k === 3 ? 6 : (c.k === 12 ? 54 : 162);
    const sqrKar = c.k === 3 ? 5 : (c.k === 12 ? 12 : 36);
    const sqrGS  = c.k === 3 ? 5 : (c.k === 12 ? 18 : 54);
    const phiK   = c.k === 3 ? 2 : (c.k === 12 ? 4 : 8);
    const stepCost = combStepFpMuls(c.k, rIntBits);
    const gKar = ((rb * sqrKar + 0.2 * rb * mulFp) * Math.sqrt(c.k)) / stepCost;
    const gGS  = ((rb * sqrGS  + 0.2 * rb * mulFp) * Math.sqrt(c.k)) / stepCost;
    const gFrob = (((rb / phiK) * sqrKar + 0.2 * rb * mulFp + 3 * mulFp) * Math.sqrt(c.k)) / stepCost;
    const gCombOnly = gFrob / Math.sqrt(c.k);
    assert(Math.abs(gKar - expectedBsgsKar[c.id]) < 0.15, `${c.id} BSGS Karabina gain ${gKar.toFixed(2)}`);
    assert(Math.abs(gGS  - expectedBsgsGS[c.id])  < 0.15, `${c.id} BSGS Granger-Scott gain ${gGS.toFixed(2)}`);
    assert(Math.abs(gFrob - expectedBsgsFrobKar[c.id]) < 0.15, `${c.id} BSGS Galbraith-Scott gain ${gFrob.toFixed(2)}`);
    assert(gCombOnly >= 2.95 && gCombOnly <= 13.15, `${c.id} BSGS comb-only gain ${gCombOnly.toFixed(2)}`);
    bsgsKar[c.id] = gKar;
    bsgsGS[c.id] = gGS;
    bsgsFrob[c.id] = gFrob;
    bsgsCombOnly[c.id] = gCombOnly;
  }
  console.log(
    `  PASSED Lemma 3.9 BSGS speedups (incl. w^1-pivot Canon_Gal): plain Karabina ${bsgsKar['bls12-184'].toFixed(1)}x-${bsgsKar['cp3-240'].toFixed(1)}x (118-128b) / ${bsgsKar['bls12-256'].toFixed(1)}x-${bsgsKar['bls24-509'].toFixed(1)}x (172-409b); Granger-Scott ${bsgsGS['cp3-240'].toFixed(1)}x-${bsgsGS['bls24-509'].toFixed(1)}x (${bsgsGS['bls12-184'].toFixed(1)}x-${bsgsGS['bls24-509'].toFixed(1)}x on k=12,24); Galbraith-Scott phi(k)-dim Frobenius ${bsgsFrob['bls12-184'].toFixed(1)}x-${bsgsFrob['bls24-509'].toFixed(1)}x (comb-only ${bsgsCombOnly['bls12-184'].toFixed(1)}x-${bsgsCombOnly['bls24-509'].toFixed(1)}x).`
  );
  console.log('PASSED Table 3: All 7 curves matched exact online stopping work, shared-D / wrap-around sensitivity, and zero-omission arithmetic.\n');
  return contBenchOut;
}

function auditDiscreteUnconditionalDivisors(contBenchIn = null) {
  console.log('=== 4. DISCRETE-DIVISOR AUDIT FOR UNCONDITIONAL TABLE 3 (STRICT mu >= mu_0 VERIFICATION) ===');
  function prunedDivisors(factors, kReq, minLog, maxLog) {
    // Pruned DFS over factor exponents: visits only divisors d in [2^minLog, 2^maxLog] with kReq | d
    // (avoids expanding all 25.6M divisors of bls24-509 while remaining 100% exact inside [minLog, maxLog]).
    const fLogs = factors.map(([f]) => bitLenFloat(f));
    const remMax = new Array(factors.length + 1).fill(0);
    for (let i = factors.length - 1; i >= 0; i--) {
      remMax[i] = remMax[i + 1] + factors[i][1] * fLogs[i];
    }
    const kBig = BigInt(kReq);
    const out = [];
    function dfs(idx, curBig, curLog) {
      if (curLog > maxLog + 1e-9) return;
      if (curLog + remMax[idx] < minLog - 1e-9) return;
      if (idx === factors.length) {
        if (curLog >= minLog && curLog <= maxLog && curBig % kBig === 0n) out.push(curBig);
        return;
      }
      const [f, e] = factors[idx];
      const fLog = fLogs[idx];
      let val = curBig;
      for (let i = 0; i <= e; i++) {
        dfs(idx + 1, val, curLog + i * fLog);
        val *= f;
      }
    }
    dfs(0, 1n, 0);
    return out;
  }
  const contBenchFallback = {
    'cp3-240': { fpEq: 49.14, dLog: 33.89 }, 'bls12-184': { fpEq: 52.15, dLog: 35.42 }, 'bn-128': { fpEq: 54.05, dLog: 36.96 },
    'bls12-256': { fpEq: 68.54, dLog: 51.69 }, 'bn254': { fpEq: 96.89, dLog: 78.29 }, 'bls12-381': { fpEq: 96.61, dLog: 78.79 }, 'bls24-509': { fpEq: 148.62, dLog: 128.78 },
  };
  const getBench = (id) => (contBenchIn ? contBenchIn[id] : contBenchFallback[id]);
  for (const c of CURVES) {
    const id = c.id;
    const bench = getBench(id);
    const pBits = bitLenFloat(c.p), rBits = bitLenFloat(c.r);
    const pIntBits = c.p.toString(2).length, rIntBits = c.r.toString(2).length;
    const wLimbs = Math.ceil(pIntBits / 64), mulsPerFp = 2 * wLimbs * wLimbs + wLimbs;
    const leafFp = combFpMulsPerLeaf(c.k, rIntBits) + basisConvFpMuls(c.k);
    const combStepFp = combStepFpMuls(c.k, rIntBits);
    // Include any prime cofactor directly so prunedDivisors is 100% exhaustive over ALL divisors of r - 1 inside [minSearchLog, maxSearchLog].
    let smoothProd = 1n;
    for (const [f, e] of c.smoothFactors) smoothProd *= f ** BigInt(e);
    const cof = (c.r - 1n) / smoothProd;
    const allFactors = cof > 1n ? [...c.smoothFactors, [cof, 1]] : c.smoothFactors;
    // For bls24-509 (25.6M total divisors), dynamically center a +/- 1.5-bit window around Table 3's continuous optimum dLog
    const minSearchLog = id === 'bls24-509' ? bench.dLog - 1.5 : 16;
    const maxSearchLog = id === 'bls24-509' ? bench.dLog + 1.5 : rBits * 0.42;
    const divs = prunedDivisors(allFactors, c.k, minSearchLog, maxSearchLog);
    let best = { fpEq: Infinity };
    for (const dBig of divs) {
      const dLog = bitLenFloat(dBig);
      if (dLog < minSearchLog || dLog > maxSearchLog) continue;
      const dVal = Math.pow(2, dLog);
      const rho = (dLog + 1) / (2 * pBits);
      if (rho >= 1) continue;
      const isOdd = (dBig & 1n) === 1n;
      const muNeed = isOdd ? 2 : 4;
      const NCBig = (c.r - 1n) / dBig;
      const NC = Math.pow(2, bitLenFloat(NCBig));
      const rhsSqrt = Math.sqrt(2 * muNeed * NC) / dVal;
      let R = Math.max(2, Math.ceil((1 + Math.sqrt(1 + 4 * rhsSqrt)) / 2));
      // Exact BigInt enforcement of strict mu = (1/2) R^2 (R-1)^2 d^2 / N_C >= mu_0 (zero float rounding slack!)
      const checkExactMu = (Rv) => {
        const Rb = BigInt(Rv);
        return Rb * Rb * (Rb - 1n) * (Rb - 1n) * dBig * dBig >= 2n * BigInt(muNeed) * NCBig;
      };
      while (R > 2 && checkExactMu(R - 1)) R--;
      while (!checkExactMu(R)) R++;
      assert(checkExactMu(R), `${id}: exact BigInt violated mu >= mu_0`);
      const D = 0.5 * R * R * (R - 1) * (R - 1);
      const muActual = (D * dVal * dVal) / NC;

      const { fpEq, L_bsgs } = evalUncondLAndCost({
        dVal, dLog, k: c.k, pBits, wLimbs, mulsPerFp, leafFp, combStepFp, R,
      });
      if (fpEq < best.fpEq) best = { fpEq, dBig, dLog, R, L_bsgs, isOdd, muActual, muNeed };
    }
    const gap = best.fpEq - bench.fpEq;
    const gapSign = gap >= 0 ? '+' : '';
    assert(gap >= -0.02 && gap <= 0.041, `${id}: unexpected discrete gap ${gap}`);
    console.log(
      `  PASSED ${id.padEnd(9)}: exact discrete d=2^${best.dLog.toFixed(2)} (${best.isOdd ? 'odd ' : 'even'}, R=${best.R}, L_B=${best.L_bsgs}, mu=${best.muActual.toFixed(2)}>=${best.muNeed}) => 2^${best.fpEq.toFixed(2)} Fp-eq (gap ${gapSign}${gap.toFixed(2)}b vs continuous)`
    );
  }
  console.log('PASSED Discrete-Divisor Unconditional Audit: all 7 smooth curves satisfy exact-BigInt mu >= mu_0 within 0.04 bits.\n');
}

function reproduceTable4() {
  console.log('=== 5. REPRODUCTION OF TABLE 4 (<10 GB TOTAL HBM, TRUE LAS VEGAS SCHED I, ZIG-ZAG/STAR SCHED II & FREEZE-AND-STREAM) ===');

  // 8x H100 SXM5 realistic 64x64->128 peak: 132 SMs * 32 IMAD.WIDE/clk * 1.98 GHz / 4 IMAD.WIDE = 2.09 T-mul64/s/GPU -> 16.7 T-mul64/s across 8x H100
  const Tmul64_8xH100 = 16.7e12;
  const Tmul64_1xH100 = Tmul64_8xH100 / 8;
  const disjointPlanOdd = computePrefixStats(Array.from({ length: 120 }, (_, i) => [i, i]), true);
  const disjointPlanEven = computePrefixStats(Array.from({ length: 120 }, (_, i) => [i, i]), false);
  // Prime-by-prime slot eviction in Zig-Zag P_inf: Cache[s] is swapped/evicted as soon as prime s finishes Phase 2!
  // Needs ONLY 1 multi-prime rolling cache (t * 8d) + 16d single-prime swap scratch (BufNew + BufC), ZERO extra I/O!
  const s2K1S = { name: 'Online K_{1,S}', liveSlots: 1, ...computePrefixStats(buildColByColK(1, 80), true) };
  const s2K2S = { name: 'Online K_{2,S}', liveSlots: 3, ...computePrefixStats(buildColByColK(2, 40), true) };
  const s2C6  = { name: 'Online C_6',     liveSlots: 3, ...computePrefixStats(buildColByColC6Blocks(25), false) };
  const s2ZZ  = { name: 'Online Zig-Zag', liveSlots: 1, ...computePrefixStats(buildZigZagPath(160), false) };
  assert.strictEqual(s2C6.totalC4, 0, 'Online C_6 blocks must be C_4-free');
  assert.strictEqual(s2ZZ.totalC4, 0, 'Online Zig-Zag P_inf must be C_4-free');

  const hbmSet = (id) => {
    const s = APPENDIX_A_SETS.find((x) => x.curveId === id && x.isHBM);
    assert(s, `Missing Appendix A HBM set for ${id}`);
    return s;
  };
  const curveById = (id) => {
    const c = CURVES.find((x) => x.id === id);
    assert(c, `Missing curve ${id}`);
    return c;
  };
  const hwConfigs = [
    {
      id: 'cp3-240', isOdd: true, pExactB: 30, recB: 12,
      outerAMulsPerEl: Math.log2(243) + 2,
      outerBMulsPerEl: raderMulsPerEl(179, 384),
      s2Plan: s2K1S,
      s1Exp64: 53.84, s1ExpFp: 48.67, s1ExpNVMe: 28.0, s1ExpIO: 1.42, s1ExpIO2TB: 1.01,
      s2Exp64: 53.29, s2ExpFp: 48.12, s2ExpNVMe: 44.7, s2ExpIO: 1.33,
    },
    {
      id: 'bls12-184', isOdd: false, pExactB: 23, recB: 13,
      outerAMulsPerEl: 2 + (2 * 6 * Math.log2(6) + 12) / 7 + (2 * 12 * Math.log2(12) + 24) / 13 + 2,
      outerBMulsPerEl: raderMulsPerEl(37, 36),
      s2Plan: s2ZZ,
      s1Exp64: 55.61, s1ExpFp: 51.21, s1ExpNVMe: 108.4, s1ExpIO: 4.57, s1ExpIO2TB: 3.17,
      s2Exp64: 55.00, s2ExpFp: 50.61, s2ExpNVMe: 149.5, s2ExpIO: 4.47, c6SaveTB: 69.1,
    },
    {
      id: 'bn-128', isOdd: false, pExactB: 16, recB: 14,
      // Direct radix-5/Winograd-5 (factor 5 | 370) + cyclic Rader-36 (factor 37 | 370) + padded Rader-48 (factor 23)
      outerAMulsPerEl: 1 + Math.log2(5) + (2 * 36 * Math.log2(36) + 72) / 37 + 2,
      outerBMulsPerEl: raderMulsPerEl(23, 48),
      s2Plan: s2ZZ,
      s1Exp64: 55.74, s1ExpFp: 52.41, s1ExpNVMe: 258.4, s1ExpIO: 7.73, s1ExpIO2TB: 5.29,
      s2Exp64: 55.28, s2ExpFp: 51.95, s2ExpNVMe: 319.2, s2ExpIO: 7.50, c6SaveTB: 94.5,
    },
  ];
  const hw = hwConfigs.map((cfg) => {
    const c = curveById(cfg.id);
    const s = hbmSet(cfg.id);
    return {
      ...cfg,
      k: Number(s.k),
      rBits: bitLenFloat(c.r),
      rIntBits: c.r.toString(2).length,
      w: s.pLimbs,
      winBits: s.winBits,
      signedComb: s.signedComb,
      d: s.d,
      n1a: Number(s.n1a),
      n1b: Number(s.n1b),
      n2: Number(s.n2),
      P: Number(s.P),
      tCRT: s.primes.length,
    };
  });

  for (const h of hw) {
    const dNum = Number(h.d), nNum = dNum / h.k;
    assert.strictEqual(h.n1a * h.n1b * h.n2, nNum);
    assert(h.P >= 2 * h.n2 - 1);
    const innerNTT_MB = (16 * h.P) / 1e6;
    const peakFFT_GB = (16 * h.n1b * h.n2) / 1e9 + innerNTT_MB / 1e3;
    const combGB = exactTwoBaseCombGB(h.k, h.w, h.rIntBits, h.winBits, h.signedComb);
    assert(peakFFT_GB + combGB < 9.25, `${h.id}: total GPU HBM ${(peakFFT_GB + combGB).toFixed(2)} >= 9.25 GB`);

    const NC = Math.pow(2, h.rBits - Math.log2(dNum));
    const pairsNeed = NC / (dNum * dNum);
    const mulsPerFp = 2 * h.w * h.w + h.w;
    const leafFp = combFpMulsPerLeaf(h.k, h.rIntBits) + basisConvFpMuls(h.k);

    const oneOuterA_64 = dNum * (h.outerAMulsPerEl + Math.log2(h.k)) * h.tCRT;
    const oneOuterB_64 = dNum * h.outerBMulsPerEl * h.tCRT;
    const oneInner_64 = h.k * h.n1a * h.n1b * h.P * Math.log2(h.P) * h.tCRT;
    const oneX_64 = oneOuterA_64 + oneOuterB_64 + oneInner_64;

    // Schedule I: Disjoint Tile-Sequential (exact 100% Las Vegas stopping expectation + tail-safe 3*E[M] index bits!)
    const s1 = evalOnlineExpectedCounts(h.isOdd ? disjointPlanOdd : disjointPlanEven, pairsNeed);
    const M1 = s1.eM, F1 = s1.eF;
    const tot64_1 =
      (F1 + M1) * oneX_64 +
      M1 * h.k * h.n1a * h.n1b * h.P * h.tCRT * 2 +
      M1 * dNum * h.tCRT * 2 + // explicit modular folding mod Y^{n2} - root
      M1 * dNum * h.tCRT * (h.w + 2) +
      h.tCRT * F1 * nNum * leafFp * mulsPerFp;
    const crtBytes = h.pExactB + 2;
    const crt1_TB = (dNum * crtBytes) / 1e12;
    const scr1_TB = (16 * dNum) / 1e12;
    const outRecs1 = M1 * dNum;
    // Tail-safe index allocation: covers >= 3*E[M] tiles (<0.0001% Las Vegas overflow tail!)
    const idxBits1 = Math.ceil(Math.log2(Math.ceil(3 * M1) * dNum));
    const capTiles1 = Math.floor(Math.pow(2, idxBits1) / dNum);
    const tailOverflowProb = Math.exp(-(h.isOdd ? (capTiles1 * capTiles1) / 2 : (capTiles1 * (capTiles1 - 1)) / 2 + 0.25 * capTiles1) / pairsNeed);
    assert(tailOverflowProb < 1e-4, `${h.id}: Las Vegas index overflow tail ${(100 * tailOverflowProb).toFixed(3)}% >= 0.01%`);
    const hashBits1 = 16 + h.recB * 8 - idxBits1;
    const localIdxBits1 = Math.ceil(Math.log2(dNum));
    const perTileHashBits1 = 16 + h.recB * 8 - localIdxBits1;
    assert(perTileHashBits1 >= hashBits1 + 5, `${h.id}: per-tile sharding should recover >= 5 free hash bits`);
    // Exact Jensen-consistent expected false hash collisions E[M^2 / 2] * d^2 / 2^hashBits
    // using E[M^2 / 2] = s1.eScanRead - 0.5 * E[M] (exact match with online scan I/O expectation!)
    const expM2Half1 = s1.eScanRead - 0.5 * M1;
    const expHashColl1 = (expM2Half1 * dNum * dNum) / Math.pow(2, hashBits1);
    const out1_TB = (outRecs1 * h.recB) / 1e12;
    const nvme1_TB = crt1_TB + scr1_TB + out1_TB;
    // Exact incremental per-tile online scan I/O: write each tile once (M1) + scan against all prior tiles (s1.eScanRead = E[sum(m+1)])
    const scan1_B = (M1 + s1.eScanRead) * dNum * h.recB;
    const io1_PB = (M1 * (h.tCRT * 48 * dNum + 2 * (h.tCRT - 1) * crtBytes * dNum) + scan1_B) / 1e15;
    const io1_2TB_PB = (M1 * (h.tCRT * 16 * dNum + 2 * (h.tCRT - 1) * crtBytes * dNum) + scan1_B) / 1e15;
    const bsgs1_64 = expHashColl1 * 2 * Math.sqrt(nNum) * combStepFpMuls(h.k, h.rIntBits) * mulsPerFp;
    const bsgs1_8gpu_sec = bsgs1_64 / Tmul64_8xH100;
    const bsgs1_1gpu_sec = bsgs1_64 / Tmul64_1xH100;
    assert(bsgs1_8gpu_sec < 0.25 && bsgs1_1gpu_sec < 2.0, `${h.id}: Stage-2 BSGS verify time ${bsgs1_8gpu_sec.toFixed(3)}s / ${bsgs1_1gpu_sec.toFixed(3)}s`);

    // 2 TB Host RAM mode: channels fitting simultaneously (2 ch on BLS12-184, 1 ch on CP3-240 & BN-128)
    const chan2TB = Math.floor(2000 / ((16 * nNum) / 1e9));
    const regen2TB = Math.ceil(h.k / chan2TB);
    const comb64_1 = h.tCRT * F1 * nNum * leafFp * mulsPerFp;
    const tot64_2TB = (tot64_1 - comb64_1) + regen2TB * comb64_1;
    const alu1_min = (tot64_1 / Tmul64_8xH100) / 60;
    const alu1_1gpu_hr = (tot64_1 / Tmul64_1xH100) / 3600;
    const alu2TB_hr = (tot64_2TB / Tmul64_8xH100) / 3600;
    const wall1_hr = (io1_PB * 1e6) / (50 * 3600);
    const wall2TB_hr = (io1_2TB_PB * 1e6) / (50 * 3600);
    assert(alu2TB_hr < wall2TB_hr * 0.5, `${h.id}: 2TB mode 8x-GPU ALU should stay comfortably hidden behind NVMe I/O`);
    if (h.id === 'cp3-240') {
      assert(Math.abs(bsgs1_1gpu_sec - 1.43) < 0.05, `CP3 1xH100 BSGS verify ${bsgs1_1gpu_sec.toFixed(2)}s`);
      assert(Math.abs(alu2TB_hr * 8 - 5.30) < 0.08, `CP3 2TB 1xH100 ALU ${(alu2TB_hr * 8).toFixed(2)}h`);
      assert(alu1_1gpu_hr / 0.55 < wall1_hr * 0.55, 'CP3-240 <16GB RAM mode should remain comfortably 1x-GPU I/O-bound');
    }

    const bucketGB = (out1_TB * 1e3) / 65536;
    assert(bucketGB < 4.0, `${h.id}: bucket size ${bucketGB} >= 4 GB`);
    assert(expHashColl1 <= 2500, `${h.id}: too many hash collisions (${expHashColl1})`);
    assert(Math.abs(Math.log2(tot64_1) - h.s1Exp64) < 0.02, `${h.id} s1 64b ${Math.log2(tot64_1)}`);
    assert(Math.abs(Math.log2(tot64_1 / mulsPerFp) - h.s1ExpFp) < 0.02, `${h.id} s1 Fp ${Math.log2(tot64_1 / mulsPerFp)}`);
    assert(Math.abs(nvme1_TB - h.s1ExpNVMe) < 0.15, `${h.id} s1 NVMe ${nvme1_TB}`);
    assert(Math.abs(io1_PB - h.s1ExpIO) < 0.05, `${h.id} s1 IO ${io1_PB}`);
    assert(Math.abs(io1_2TB_PB - h.s1ExpIO2TB) < 0.05, `${h.id} s1 IO2TB ${io1_2TB_PB}`);

    // Schedule II: Online Edge-by-Edge Vertex-Cached (1 multi-prime rolling cache + 16d swap scratch!)
    //   - CP3-240 (odd d): 1-Row Star K_{1,S}
    //   - BLS12-184 & BN-128 (even d): C_4-free 1-Slot Rolling Zig-Zag Path P_inf (prime-by-prime slot eviction saves 69-95 TB vs C_6!)
    const s2 = evalOnlineExpectedCounts(h.s2Plan, pairsNeed);
    const M2 = s2.eM, F2 = s2.eF;
    const tot64_2 =
      (F2 + M2) * oneOuterA_64 +
      (3 * M2) * (oneOuterB_64 + oneInner_64) +
      M2 * h.k * h.n1a * h.n1b * h.P * h.tCRT * 2 +
      M2 * dNum * h.tCRT * 2 + // explicit modular folding mod Y^{n2} - root
      M2 * dNum * h.tCRT * (h.w + 2) +
      h.tCRT * F2 * nNum * leafFp * mulsPerFp;
    const crt2_TB = crt1_TB; // ONLY ONE active CRT accumulator!
    const scr2_TB = (h.s2Plan.liveSlots * h.tCRT * 8 * dNum + 16 * dNum) / 1e12;
    const out2_TB = (M2 * dNum * h.recB) / 1e12;
    const nvme2_TB = crt2_TB + scr2_TB + out2_TB;
    const bucket2GB = (out2_TB * 1e3) / 65536;
    assert(bucket2GB < 4.0, `${h.id} Sched II: bucket size ${bucket2GB} >= 4 GB`);
    const idxBits2 = Math.ceil(Math.log2(Math.ceil(3 * M2) * dNum));
    const capTiles2 = Math.floor(Math.pow(2, idxBits2) / dNum);
    const tailOverflow2 = Math.exp(-h.s2Plan.deffs[Math.min(capTiles2, h.s2Plan.deffs.length - 1)] / pairsNeed);
    assert(tailOverflow2 < 1e-4, `${h.id} Sched II: Las Vegas index overflow tail ${(100 * tailOverflow2).toFixed(3)}% >= 0.01%`);
    const hashBits2 = 16 + h.recB * 8 - idxBits2;
    assert.strictEqual(hashBits2, hashBits1, `${h.id} Sched II: hashBits ${hashBits2} != Sched I ${hashBits1}`);
    const expM2Half2 = s2.eScanRead - 0.5 * M2;
    const expHashColl2 = (expM2Half2 * dNum * dNum) / Math.pow(2, hashBits2);
    const bsgs2_8gpu_sec = (expHashColl2 * 2 * Math.sqrt(nNum) * combStepFpMuls(h.k, h.rIntBits) * mulsPerFp) / Tmul64_8xH100;
    assert(expHashColl2 <= 2500 && bsgs2_8gpu_sec < 0.30, `${h.id} Sched II: hash coll ${expHashColl2.toFixed(0)} / BSGS ${bsgs2_8gpu_sec.toFixed(3)}s`);
    const scan2_B = (M2 + s2.eScanRead) * dNum * h.recB;
    const io2_PB = (h.tCRT * (F2 * 8 * dNum + M2 * 32 * dNum) + M2 * 2 * (h.tCRT - 1) * crtBytes * dNum + scan2_B) / 1e15;

    assert(nvme1_TB < nvme2_TB && io2_PB < io1_PB && tot64_2 < tot64_1 && io1_2TB_PB < io2_PB, `${h.id}: Pareto frontier violated`);
    assert(Math.abs(Math.log2(tot64_2) - h.s2Exp64) < 0.02, `${h.id} s2 64b ${Math.log2(tot64_2)}`);
    assert(Math.abs(Math.log2(tot64_2 / mulsPerFp) - h.s2ExpFp) < 0.02, `${h.id} s2 Fp ${Math.log2(tot64_2 / mulsPerFp)}`);
    assert(Math.abs(nvme2_TB - h.s2ExpNVMe) < 0.25, `${h.id} s2 NVMe ${nvme2_TB}`);
    assert(Math.abs(io2_PB - h.s2ExpIO) < 0.05, `${h.id} s2 IO ${io2_PB}`);
    const wall2_hr = (io2_PB * 1e6) / (50 * 3600);
    const expWall = { 'cp3-240': [7.9, 5.6, 7.4], 'bls12-184': [25.4, 17.6, 24.8], 'bn-128': [43.0, 29.4, 41.7] }[h.id];
    assert(Math.abs(wall1_hr - expWall[0]) < 0.15 && Math.abs(wall2TB_hr - expWall[1]) < 0.15 && Math.abs(wall2_hr - expWall[2]) < 0.15,
      `${h.id} Table 4 wall hours ${wall1_hr.toFixed(1)}/${wall2TB_hr.toFixed(1)}/${wall2_hr.toFixed(1)} vs ${expWall.join('/')}`);

    const compRatio = tot64_1 / tot64_2;
    const nvmeRatio = nvme2_TB / nvme1_TB;
    const oneGpuNote = h.id === 'cp3-240' ? `, 1xH100 ${(alu1_1gpu_hr).toFixed(1)}h peak` : '';
    console.log(
      `  ${h.id.padEnd(9)} [Sched I ] | HBM=${peakFFT_GB.toFixed(2)}+${combGB.toFixed(2)}=${(peakFFT_GB+combGB).toFixed(2)} GB (inner ${innerNTT_MB.toFixed(1)}MB) | E[M]=${M1.toFixed(2)} | 2^${Math.log2(tot64_1).toFixed(2)} 64b (2^${Math.log2(tot64_1 / mulsPerFp).toFixed(2)} Fp, ${alu1_min.toFixed(0)}m 8xALU${oneGpuNote}) | NVMe=${nvme1_TB.toFixed(1)} TB (${h.recB}B/rec, ${hashBits1}b, ${Math.round(expHashColl1)} coll, ${bucketGB.toFixed(2)}GB/bkt) | I/O=${io1_PB.toFixed(2)} PB (${io1_2TB_PB.toFixed(2)} PB @2TB RAM, ${chan2TB}ch, ${alu2TB_hr.toFixed(1)}h peak ALU)`
    );
    console.log(
      `  ${h.id.padEnd(9)} [Sched II] | ${h.s2Plan.name.padEnd(14)} (E[F]=${F2.toFixed(2)}, E[M]=${M2.toFixed(2)}, ${h.s2Plan.liveSlots} slot${h.s2Plan.liveSlots>1?'s':''}) | 2^${Math.log2(tot64_2).toFixed(2)} 64b (2^${Math.log2(tot64_2 / mulsPerFp).toFixed(2)} Fp, ${compRatio.toFixed(2)}x lower) | NVMe=${nvme2_TB.toFixed(1)} TB (${nvmeRatio.toFixed(2)}x) | I/O=${io2_PB.toFixed(2)} PB`
    );
    if (h.id === 'cp3-240') {
      // Verify K_{2,S} option: 3-slot 1-CRT-accum (76.2 TB) vs 2-slot lockstep 2-CRT-accum (68.8 TB), 1.30 PB / 7.2 h, 47.86b Fp-eq
      // (Since neither Row 0 nor Row 1 dies in K_{2,S}, avoiding a 3rd multi-prime slot for Col v requires executing (0,v) & (1,v) in lockstep with 2 CRT accumulators;
      //  charging +8d scratch on un-evicted 3-slot K_{2,S} vs +16d on 1-slot K_{1,S} is conservative against Schedule II.)
      const sk2 = evalOnlineExpectedCounts(s2K2S, pairsNeed);
      const totK2 = (sk2.eF + sk2.eM) * oneOuterA_64 + (3 * sk2.eM) * (oneOuterB_64 + oneInner_64) + sk2.eM * h.k * h.n1a * h.n1b * h.P * h.tCRT * 2 + sk2.eM * dNum * h.tCRT * 2 + sk2.eM * dNum * h.tCRT * (h.w + 2) + h.tCRT * sk2.eF * nNum * leafFp * mulsPerFp;
      const nvmeK2_TB = (dNum * crtBytes + s2K2S.liveSlots * h.tCRT * 8 * dNum + 8 * dNum + sk2.eM * dNum * h.recB) / 1e12;
      const nvmeK2_2crt_TB = (2 * dNum * crtBytes + 2 * h.tCRT * 8 * dNum + 16 * dNum + sk2.eM * dNum * h.recB) / 1e12;
      const ioK2_PB = (h.tCRT * (sk2.eF * 8 * dNum + sk2.eM * 32 * dNum) + sk2.eM * 2 * (h.tCRT - 1) * crtBytes * dNum + (sk2.eM + sk2.eScanRead) * dNum * h.recB) / 1e15;
      assert(Math.abs(Math.log2(totK2 / mulsPerFp) - 47.86) < 0.02);
      assert(Math.abs(nvmeK2_TB - 76.2) < 0.15, `CP3 K2S 1-CRT NVMe ${nvmeK2_TB}`);
      assert(Math.abs(nvmeK2_2crt_TB - 68.8) < 0.15, `CP3 K2S 2-CRT lockstep NVMe ${nvmeK2_2crt_TB}`);
      assert(Math.abs(ioK2_PB - 1.30) < 0.02, `CP3 K2S IO ${ioK2_PB}`);
    } else if (h.c6SaveTB !== undefined) {
      // Verify 1-slot rolling Zig-Zag NVMe savings vs BOTH un-evicted 3-slot C_6 (3*t*8d + 8d, conservative by 8d against Zig-Zag)
      // AND prime-evicted 2-slot C_6 (2*t*8d + 16d, exact apples-to-apples 1-slot reduction).
      const sc6 = evalOnlineExpectedCounts(s2C6, pairsNeed);
      const nvmeC6_TB = (dNum * crtBytes + s2C6.liveSlots * h.tCRT * 8 * dNum + 8 * dNum + sc6.eM * dNum * h.recB) / 1e12;
      const nvmeC6_evict_TB = (dNum * crtBytes + 2 * h.tCRT * 8 * dNum + 16 * dNum + sc6.eM * dNum * h.recB) / 1e12;
      const ioC6_PB = (h.tCRT * (sc6.eF * 8 * dNum + sc6.eM * 32 * dNum) + sc6.eM * 2 * (h.tCRT - 1) * crtBytes * dNum + (sc6.eM + sc6.eScanRead) * dNum * h.recB) / 1e15;
      assert(Math.abs(ioC6_PB - io2_PB) < 0.005, `${h.id} C6 vs Zig-Zag I/O mismatch: ${ioC6_PB.toFixed(4)} vs ${io2_PB.toFixed(4)} PB`);
      assert(Math.abs((nvmeC6_TB - nvme2_TB) - h.c6SaveTB) < 0.15, `${h.id} C6 save ${nvmeC6_TB - nvme2_TB}`);
      const expEvictSave = h.id === 'bls12-184' ? 37.2 : 52.4;
      assert(Math.abs((nvmeC6_evict_TB - nvme2_TB) - expEvictSave) < 0.25, `${h.id} C6 evicted save ${nvmeC6_evict_TB - nvme2_TB}`);
    }
  }

  // Disk-Bounded CP3-240 via Freeze-and-Stream (Theorem 4.3, 1x 16 GiB GPU + single 4 TB enterprise NVMe SSD, 6.21 GB HBM!)
  // Freezes M0=7 known-base tiles (2.16 TB) + 1 streaming tile merge buffer (0.31 TB) + CRT (0.82 TB) + scratch (0.41 TB) = 3.71 TB!
  // Zero DP filter, exact unconditional geometric Las Vegas stopping E[M_stream] <= 1/mu_1 + 1 = 2,062.4!
  const dDesk = 3n ** 4n * 179n * 1776251n;
  assert.strictEqual((CURVES[0].r - 1n) % dDesk, 0n, 'cp3-240FS: dDesk does not divide r-1');
  assert.strictEqual(dDesk % 3n, 0n, 'cp3-240FS: k=3 does not divide dDesk');
  const dD = Number(dDesk), nD = dD / 3;
  const NC_D = Math.pow(2, bitLenFloat((CURVES[0].r - 1n) / dDesk));
  const crtD_TB = (dD * 32) / 1e12;
  const scrD_TB = (16 * dD) / 1e12;
  const M0_fs = 7;
  const recB_fs = 12;
  const tileTB_fs = (dD * recB_fs) / 1e12; // 0.309 TB/tile
  const frozenTB_fs = M0_fs * tileTB_fs;   // 2.163 TB
  const nvmeFS_TB = crtD_TB + scrD_TB + frozenTB_fs + tileTB_fs; // 3.708 TB <= 3.71 TB
  const S0_fs = M0_fs * dD;
  const mu1_fs = (dD * S0_fs) / NC_D;
  const expStream_fs = 1 / (1 - Math.exp(-mu1_fs)); // 2,061.9 (unconditional PZ bound: (1+mu1)/mu1 = 2,062.4!)
  const uncondPZ_fs = (1 + mu1_fs) / mu1_fs;
  const expTotal_fs = M0_fs + expStream_fs; // 2,068.9 expected total tiles (M_0 = 7 frozen + 2,061.9 streamed)
  const idxBits_fs = Math.ceil(Math.log2(S0_fs)); // 38 bits
  const hashBits_fs = 16 + recB_fs * 8 - idxBits_fs; // 74 bits
  const falseHash_fs = (expStream_fs * dD * S0_fs) / Math.pow(2, hashBits_fs); // ~507 false hits (~0.12s on 1xH100 BSGS!)
  const P_d = 1 << 22;
  const oneOuterA_d = dD * (Math.log2(27) + 2 + Math.log2(3)) * 9;
  const oneOuterB_d = dD * raderMulsPerEl(179, 384) * 9;
  const oneInner_d = 3 * 27 * 179 * P_d * Math.log2(P_d) * 9;
  const oneX_d = oneOuterA_d + oneOuterB_d + oneInner_d;
  const leafFp_cp3 = combFpMulsPerLeaf(3, CURVES[0].r.toString(2).length) + basisConvFpMuls(3);
  const comb64_fs = 9 * (2 * expTotal_fs) * nD * leafFp_cp3 * 36;
  const tot64_fs = (3 * expTotal_fs) * oneX_d + expTotal_fs * 3 * 27 * 179 * P_d * 9 * 2 + expTotal_fs * dD * 9 * 2 + expTotal_fs * dD * 9 * 6 + comb64_fs;
  // 192 GB host-RAM mode holds 1 of k=3 channels (137 GB) -> 3x comb leaf regeneration -> 2^{55.21} Fp-eq
  const tot64_fs_192GB = (tot64_fs - comb64_fs) + 3 * comb64_fs;
  const fpEq_fs = Math.log2(tot64_fs / 36);
  const fpEq_fs_192GB = Math.log2(tot64_fs_192GB / 36);
  // Transparent Freeze-and-Stream SSD I/O volume (<16 GB host RAM vs 192 GB host RAM holding 1 full 137 GB channel):
  const ioFS_lowRAM_PB = (expTotal_fs * (9 * 48 * dD + 16 * 32 * dD + 2 * 12 * dD) + expStream_fs * frozenTB_fs * 1e12) / 1e15;
  const ioFS_lowRAM_W_PB = (expTotal_fs * (9 * 24 * dD + 8 * 32 * dD + 12 * dD)) / 1e15; // 25.79 PB written (frozen scan is read-only)
  const ioFS_192GB_PB  = (expTotal_fs * (9 * 16 * dD + 16 * 32 * dD + 2 * 12 * dD) + expStream_fs * frozenTB_fs * 1e12) / 1e15;
  assert(Math.abs(ioFS_lowRAM_PB - 56.0) < 0.1, `cp3-240FS low-RAM IO PB ${ioFS_lowRAM_PB}`);
  assert(Math.abs(ioFS_192GB_PB - 40.7) < 0.1, `cp3-240FS 192GB IO PB ${ioFS_192GB_PB}`);
  assert(Math.abs(expStream_fs - 2061.9) < 0.1 && Math.abs(uncondPZ_fs - 2062.4) < 0.1);
  assert.strictEqual(hashBits_fs, 74, `cp3-240FS hashBits ${hashBits_fs}`);
  assert(Math.abs(ioFS_lowRAM_W_PB - 25.8) < 0.1, `cp3-240FS write PB ${ioFS_lowRAM_W_PB}`);
  assert(Math.abs(Math.log2(tot64_fs) - 59.07) < 0.02, `cp3-240FS 64b ${Math.log2(tot64_fs)}`);
  assert(Math.abs(fpEq_fs - 53.90) < 0.02, `cp3-240FS Fp ${fpEq_fs}`);
  assert(Math.abs(fpEq_fs_192GB - 55.21) < 0.02, `cp3-240FS 192GB Fp ${fpEq_fs_192GB}`);
  assert(fpEq_fs < 54.16, 'Freeze-and-Stream on 4 TB SSD nominal Fp-eq ledger should sit below 54.16b Model-B Conj. NFS (distinct cost units)');
  assert(Math.abs(nvmeFS_TB - 3.71) < 0.02);
  assert(falseHash_fs < 600);
  const innerFS_MB = (16 * P_d) / 1e6;
  const fftFS_GB = (16 * 179 * 1776251) / 1e9 + innerFS_MB / 1e3;
  const combFS_GB = exactTwoBaseCombGB(3, 4, CURVES[0].r.toString(2).length, 20, false);
  assert(Math.abs((fftFS_GB + combFS_GB) - 6.21) < 0.02);
  console.log(
    `  cp3-240FS [Freeze  ] | HBM=${fftFS_GB.toFixed(2)}+${combFS_GB.toFixed(2)}=${(fftFS_GB + combFS_GB).toFixed(2)} GB (inner ${innerFS_MB.toFixed(1)}MB) | M0=${M0_fs} frozen + E[M_str]=${expStream_fs.toFixed(1)} (uncond PZ <=${uncondPZ_fs.toFixed(1)}) => 2^${Math.log2(tot64_fs).toFixed(2)} 64b (2^${fpEq_fs.toFixed(2)} Fp vs 54.16b nominal NFS [distinct units], 2^${fpEq_fs_192GB.toFixed(2)} Fp @192GB RAM, ${hashBits_fs}b hash, ${Math.round(falseHash_fs)} coll) | NVMe=${nvmeFS_TB.toFixed(2)} TB | I/O=${ioFS_lowRAM_PB.toFixed(1)} PB (${ioFS_192GB_PB.toFixed(1)} PB @192GB RAM)`
  );

  // Verify Corollary 4.4 CP3-240 precomputation metrics (M0=20 via K_{4,5})
  const dCP3 = Number(CURVES[0].optimalD);
  const NC_CP3 = Math.pow(2, bitLenFloat((CURVES[0].r - 1n) / CURVES[0].optimalD));
  const muPre = (20 * dCP3 * dCP3) / NC_CP3;
  const p1Pre = 1 - Math.exp(-muPre);
  const p1PrePZ = muPre / (1 + muPre);
  const expOnlineTiles = 1 / p1Pre;
  const expOnlinePZ = 1 / p1PrePZ;
  const tablePreTB = (20 * dCP3 * 12) / 1e12;
  const scanPreHr = (tablePreTB * 1e3) / (50 * 3600);
  const oneTileTB = (9 * 48 * dCP3 + 2 * 8 * 32 * dCP3 + 2 * 12 * dCP3) / 1e12;
  const oneTile2TB = (9 * 16 * dCP3 + 2 * 8 * 32 * dCP3 + 2 * 12 * dCP3) / 1e12;
  const tileHrLow = ((oneTile2TB + tablePreTB) * 1e3) / (50 * 3600);
  const tileHrHigh = ((oneTileTB + tablePreTB) * 1e3) / (50 * 3600);
  assert(Math.abs(muPre - 1.01) < 0.01 && Math.abs(100 * p1Pre - 63.6) < 0.1);
  assert(Math.abs(100 * p1PrePZ - 50.26) < 0.1 && expOnlinePZ <= 1.995);
  assert(Math.abs(expOnlineTiles - 1.57) < 0.01 && Math.abs(tablePreTB - 55.6) < 0.1);
  assert(Math.abs(scanPreHr - 0.31) < 0.01 && Math.abs(tileHrLow - 1.18) < 0.01 && Math.abs(tileHrHigh - 1.56) < 0.01);
  console.log(
    `  PASSED Cor 4.4 [CP3-240 Precomp]: K_{4,5} (${(60/29).toFixed(2)}x), ${tablePreTB.toFixed(1)} TB table, mu=${muPre.toFixed(2)} (${(100*p1Pre).toFixed(1)}%, ${expOnlineTiles.toFixed(2)} exp tiles, ${tileHrLow.toFixed(2)}-${tileHrHigh.toFixed(2)} h/tile incl. ${scanPreHr.toFixed(2)} h scan).`
  );
  console.log('PASSED Table 4: All <10 GB HBM dual-schedule blueprints & Las Vegas stopping I/O budgets verified.\n');
}

function verifyLiveBLS184Constants() {
  console.log('=== 6. SECTION 7.2 & TABLE 5 ANALYTICAL CONSTANTS AUDIT (LIVE BLS12-184 CAMPAIGN) ===');
  const bls = CURVES.find((c) => c.id === 'bls12-184');
  const d = CPU_BLS184_SET.d;
  const dNum = Number(d);
  assert.strictEqual(d, 730869612564n, 'CAND_730B_P20 d mismatch');
  assert.strictEqual((bls.r - 1n) % d, 0n, 'CAND_730B_P20 d does not divide r-1');
  assert(Math.abs(bitLenFloat(d) - 39.411) < 0.001, `log2(d) = ${bitLenFloat(d)}`);
  assert.strictEqual(3n * d, 2192608837692n, '3-tile trace count mismatch');

  // Exact F_{p^12} field width vs nominal 12 * 184 = 2208
  const exactFp12Bits = (bls.p ** 12n).toString(2).length;
  assert.strictEqual(exactFp12Bits, 2203, `exact F_{p^12} width ${exactFp12Bits} != 2203`);
  assert.strictEqual(12 * bls.p.toString(2).length, 2208, 'nominal F_{p^12} width mismatch');

  // Inner P = 2^20 padding ratio for n2 = 488,893
  const padRatio = Number(CPU_BLS184_SET.P) / (2 * Number(CPU_BLS184_SET.n2));
  assert(Math.abs(padRatio - 1.072) < 0.001, `P=2^20 pad ratio ${padRatio}`);

  // Signed-digit comb (W=5, b=28, 4-limb IFMA52 = 384 B/elem): 4 full windows + L2-resident Window 4
  const elemBytesIFMA52 = 12 * 4 * 8; // 384 B per F_{p^12} element (4 x 52-bit limbs in uint64)
  const fullCombGiB = (2 * 4 * (1 << 27) * elemBytesIFMA52) / (1024 ** 3);
  assert.strictEqual(fullCombGiB, 384, `384 GiB comb mismatch: ${fullCombGiB}`);
  const win4NonId = Number((bls.r + (1n << 113n) - 1n) / (1n << 113n));
  const win4KiB = ((win4NonId + 1) * elemBytesIFMA52) / 1024;
  assert(win4KiB > 504 && win4KiB <= 505, `Window-4 L2 size ${win4KiB.toFixed(2)} KiB`);

  // 16 working prime buffers (2 vertices x 8 primes) at 50-bit packing (6.25 B/elem)
  const workBufTB = (16 * dNum * 6.25) / 1e12;
  assert(Math.abs(workBufTB - 73.1) < 0.05, `working buffers ${workBufTB.toFixed(2)} TB != 73.1 TB`);

  // Lossless V2 FrozenShard10 (10 B/rec + 4096 * 2^24 B 24-bit prefix tables) vs 13 B/rec raw shard
  const rawTileTB = (dNum * 13) / 1e12;
  const frozen10TB = (dNum * 10 + 4096 * (1 << 24)) / 1e12;
  const savingPct = (1 - frozen10TB / rawTileTB) * 100;
  assert(Math.abs(frozen10TB - 7.38) < 0.01, `FrozenShard10 ${frozen10TB.toFixed(3)} TB != 7.38 TB`);
  assert(Math.abs(savingPct - 22.35) < 0.05, `FrozenShard10 saving ${savingPct.toFixed(2)}%`);

  // M0 = 8 peak NVMe (16 working buffers + 8 frozen tiles + 20% punch-hole live 13B shard overlap)
  const peakNVMeTB = workBufTB + 8 * frozen10TB + 0.2 * rawTileTB;
  assert(Math.abs(peakNVMeTB - 134.01) < 0.02, `M0=8 peak NVMe ${peakNVMeTB.toFixed(3)} TB != 134.01 TB`);

  // Exact M0 = 8 Freeze-and-Stream Zig-Zag expectation E[M] = 9.11:
  //   - m = 0..7 frozen along Zig-Zag P_inf (even d: P2 = m-1, within-tile = 0.25*M)
  //   - m = 8 shares 1 vertex with frozen tile 7 (+7 disjoint + 0.5 P3 + 0.25 within = +7.75)
  //   - m >= 9 disjoint from all 8 frozen tiles (+8 disjoint + 0.25 within = +8.25)
  const NC = Math.pow(2, bitLenFloat((bls.r - 1n) / d));
  const pairsNeed = NC / (dNum * dNum);
  let eM_M0 = 0, deff = 0;
  for (let m = 0; m < 300; m++) {
    const surv = Math.exp(-deff / pairsNeed);
    if (surv < 1e-12) break;
    eM_M0 += surv;
    if (m < 8) {
      const M = m + 1;
      deff = (M * (M - 1)) / 2 - 0.5 * Math.max(0, M - 1) + 0.25 * M;
    } else {
      deff += (m === 8 ? 7.75 : 8.25);
    }
  }
  assert(Math.abs(eM_M0 - 9.11) < 0.01, `M0=8 Freeze-and-Stream Zig-Zag E[M] = ${eM_M0.toFixed(4)} != 9.11`);
  console.log(
    `  PASSED Section 7.2/Table 5: d=${d} (2^${bitLenFloat(d).toFixed(3)}), 3d=${3n * d}, F_{p^12}=${exactFp12Bits}b, pad=${padRatio.toFixed(3)}x, comb=${fullCombGiB} GiB + ${win4KiB.toFixed(1)} KiB W4, 16buf=${workBufTB.toFixed(2)} TB, FrozenShard10=${frozen10TB.toFixed(2)} TB (-${savingPct.toFixed(1)}%), M0=8 peak=${peakNVMeTB.toFixed(2)} TB, E[M]=${eM_M0.toFixed(2)}.\n`
  );
}

if (require.main === module) {
  const contBench = reproduceTable3();
  auditDiscreteUnconditionalDivisors(contBench);
  reproduceTable4();
  verifyLiveBLS184Constants();
}

module.exports = { reproduceTable3, auditDiscreteUnconditionalDivisors, reproduceTable4, verifyLiveBLS184Constants };
