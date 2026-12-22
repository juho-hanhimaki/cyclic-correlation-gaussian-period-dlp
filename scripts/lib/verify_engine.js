'use strict';

/**
 * Core engine, Explicit-CRT RNS, Kummer eigenbasis, 3-level split,
 * mirror involution, character-moment, and escalation verifications:
 *   - Theorems 3.1, 3.2, 3.5(1), 4.2, 4.3
 *   - Propositions 3.3, 3.6
 *   - Lemmas 3.8, 3.9
 *   - Corollary 4.4 & Remark 4.5
 */

const assert = require('assert');
const { mod, posMod, powMod, isPrime64, makeFp2, findOrderRoot, buildFp3NormalContext } = require('./math');
const { APPENDIX_A_SETS } = require('./curves_data');
const { verifyKummer12AndCanonGal, verifyKummer24AndCanonGal3 } = require('./verify_kummer');
const {
  verify3LevelRaderSplit,
  verifyK11MultiplicityAudit,
  verifyZeroSentinelNorm,
  verifyCharacterMomentHierarchy,
  verifyPaddedSmoothRader,
  verifyLazySpectralGemm,
  verifyKappaNeqKappaBar,
  verifyOddComplexParsevalAndSentinel,
  verifyNonSmoothPrimeN,
  verifyRemarkK0PartialFrob,
  verifySection5Obstructions,
} = require('./verify_combinatorics');

// =========================================================================
// 1. THEOREMS 3.1, 3.2 (MULTI-PRIME EXPLICIT-CRT RNS), 3.5(1), PROP 3.3
//    (MONTGOMERY R_M^{-2} CANCELLATION), PROP 3.6, LEMMAS 3.8-3.9, AND
//    END-TO-END THEOREMS 4.2-4.3 + COR 4.4 + REM 4.5
// =========================================================================
function verifyEngineAndRecovery() {
  const p = 701n, r = 492103n, d = 27n;
  const kDeg = 3, nOrb = 9, n1 = 3, n2 = 3;
  assert.strictEqual(p % 6n, 5n);
  assert.strictEqual(p * p + p + 1n, r);
  assert(isPrime64(p) && isPrime64(r));
  assert.strictEqual((r - 1n) % d, 0n);

  const { add3: addF3, mul3: mulF3, pow3: powF3, frob3: frobF3, g, toNormal, toDual } = buildFp3NormalContext(p, r, 1n);

  const omega = findOrderRoot(d, r);
  let cFrob = 0;
  for (let c = 1; c < kDeg; c++) {
    if (powMod(omega, BigInt(c * nOrb), r) === p % r) cFrob = c;
  }
  const cBar = cFrob === 1 ? 1 : 2;
  assert.strictEqual((cFrob * cBar) % kDeg, 1);

  function buildComb(base, winBits, numWins) {
    const tables = [];
    for (let w = 0; w < numWins; w++) {
      const step = powF3(base, 1n << BigInt(w * winBits));
      const tbl = [[1n, 0n, 0n]];
      for (let v = 1; v < (1 << winBits); v++) tbl.push(mulF3(tbl[v - 1], step));
      tables.push(tbl);
    }
    return tables;
  }
  function combPow(tables, winBits, e) {
    let res = [1n, 0n, 0n];
    const mask = (1n << BigInt(winBits)) - 1n;
    for (let w = 0; w < tables.length; w++) {
      const idx = Number((e >> BigInt(w * winBits)) & mask);
      if (idx !== 0) res = mulF3(res, tables[w][idx]);
    }
    return res;
  }

  const aSecret = 314159n;
  const z = powF3(g, aSecret);
  const combG = buildComb(g, 5, 4);
  const combZ = buildComb(z, 5, 4);
  for (let i = 0; i < Number(d); i++) {
    const e = mod(777n * powMod(omega, BigInt(i), r), r);
    assert.deepStrictEqual(combPow(combG, 5, e), powF3(g, e));
  }
  console.log('PASSED Lemma 3.8: Fixed-base multi-window comb leaf generation matched 27/27 leaves (0 errors).');

  // Helper: Multi-prime Explicit-CRT RNS evaluator for Frobenius-folded hybrid-split correlation
  // Takes L independent shifts (lambda_l, c_l) and evaluates F_{u,v}[j] = sum_l c_l * T_H(g^{lambda_l*(alpha + beta*a*w^j)}) mod p
  // using 3 SMALL CRT primes (no single prime exceeds d*(p-1)^2/4) + Explicit-CRT RNS (float64 & Q4.12).
  const smallCRTPrimes = [1009n, 1063n, 1117n]; // each == 1 mod 9, prod = 1.198e9 >> L*d*(p-1)^2 for L<=10
  for (const qs of smallCRTPrimes) {
    assert(isPrime64(qs) && (qs - 1n) % 9n === 0n);
    assert(qs < (d * (p - 1n) * (p - 1n)) / 4n); // strictly proves multi-prime RNS is required
  }
  const Qprod = smallCRTPrimes.reduce((a, b) => a * b, 1n);
  const QmodP = Qprod % p;
  const rnsParams = smallCRTPrimes.map((qs) => {
    const Ms = Qprod / qs;
    const invMs = powMod(Ms % qs, qs - 2n, qs);
    return { qs, MsModP: Ms % p, invMs };
  });

  // Explicit-CRT RNS with nearest-integer quotient rounding (Theorem 3.2 Step 3),
  // verified BOTH in IEEE-754 float64 AND in packed 2-byte Q4.12 fixed-point (Schedule I hardware layout).
  // Optional pre-multiplied constant `scaleModP` supports Proposition 3.3's zero-cost Montgomery R_M^{-2} cancellation.
  function explicitCRTRNSModP(residues, useQ412 = false, scaleModP = 1n) {
    let sumModP = 0n;
    let sumFloat = 0.0;
    let sumQ412 = 0; // signed Q4.12 (scale 4096)
    const QmodPEff = mod(QmodP * scaleModP, p);
    for (let s = 0; s < rnsParams.length; s++) {
      const { qs, MsModP, invMs } = rnsParams[s];
      const MsModPEff = mod(MsModP * scaleModP, p);
      let ys = (residues[s] * invMs) % qs;
      if (ys > (qs - 1n) / 2n) ys -= qs; // centered y_s in (-q_s/2, q_s/2]
      sumModP = mod(sumModP + mod(ys, p) * MsModPEff, p);
      const frac = Number(ys) / Number(qs);
      sumFloat += frac;
      sumQ412 += Math.round(frac * 4096);
      assert(sumQ412 >= -32768 && sumQ412 <= 32767, `explicitCRTRNSModP Q4.12 Int16 overflow: ${sumQ412}`);
    }
    const kQuot = useQ412 ? BigInt(Math.round(sumQ412 / 4096)) : BigInt(Math.round(sumFloat));
    return mod(sumModP - mod(kQuot, p) * QmodPEff, p);
  }

  function evalMultiShiftFrobeniusHybridRNS(alpha, beta, shifts, opt = {}) {
    const omUse = opt.omega ?? omega;
    const cFrobUse = opt.cFrob ?? cFrob;
    const cBarUse = opt.cBar ?? cBar;
    const montScale = opt.montScale ?? 1n; // Montgomery factor R_M mod p left on both primal & dual leaves
    const crtCancel = opt.crtCancel ?? 1n; // Pre-multiplied Explicit-CRT factor (R_M^{-2} mod p)
    const lift = (v) => (v > (p - 1n) / 2n ? v - p : v);
    // Verify multi-prime RNS guard margin (>= 1 bit above L*d*(p-1)^2/4, i.e., Qprod > L*d*(p-1)^2)
    assert(Qprod > BigInt(shifts.length) * d * (p - 1n) * (p - 1n));

    // Precompute orbit normal & c_l-scaled trace-dual coordinates for all L shifts
    const aNormL = [], bDualL = [];
    for (const { lam, coeff } of shifts) {
      const an = [], bd = [];
      for (let i = 0; i < nOrb; i++) {
        const wi = powMod(omUse, BigInt(i), r);
        const aExp = mod(lam * alpha * wi, r);
        const bExp = mod(lam * beta * wi, r);
        an.push(toNormal(combPow(combG, 5, aExp)).map((v) => lift(mod(v * montScale, p))));
        // Scale trace-dual coords by c_l (and montScale if skipping from_mont) mod p PRIOR to signed integer lifting
        bd.push(toDual(combPow(combZ, 5, bExp)).map((v) => lift(mod(v * coeff * montScale, p))));
      }
      aNormL.push(an);
      bDualL.push(bd);
    }

    // Evaluate per CRT prime q_s (strictly decoupled channels & hybrid slots)
    const resPerPrime = smallCRTPrimes.map(() => new Array(Number(d)).fill(0n));
    for (let sIdx = 0; sIdx < smallCRTPrimes.length; sIdx++) {
      const Q = smallCRTPrimes[sIdx];
      const psi = findOrderRoot(9, Q);
      const zetaK = powMod(psi, BigInt(n1), Q);
      const omegaN1 = powMod(psi, BigInt(kDeg), Q);
      const Schan = Array.from({ length: kDeg }, () => new Array(nOrb).fill(0n));

      for (let w = 0; w < kDeg; w++) {
        const gammaW = powMod(zetaK, BigInt(posMod(-w * cBarUse, kDeg)), Q);
        const etaW = powMod(psi, BigInt(posMod(w * cBarUse, kDeg * n1)), Q);
        const slotAccum = Array.from({ length: n1 }, () => new Array(n2).fill(0n));

        for (let l = 0; l < shifts.length; l++) {
          const aHat = [], bHat = [];
          for (let i = 0; i < nOrb; i++) {
            let sa = 0n, sb = 0n;
            for (let u = 0; u < kDeg; u++) {
              sa = mod(sa + aNormL[l][i][u] * powMod(zetaK, BigInt(posMod(w * u, kDeg)), Q), Q);
              sb = mod(sb + bDualL[l][i][u] * powMod(zetaK, BigInt(posMod(-w * u, kDeg)), Q), Q);
            }
            aHat.push(sa);
            bHat.push(sb);
          }
          const Arev = new Array(nOrb).fill(0n);
          Arev[0] = aHat[0];
          for (let i = 1; i < nOrb; i++) Arev[nOrb - i] = (gammaW * aHat[i]) % Q;
          const Bpol = bHat;

          // Spectral inner product accumulated across l = 0..L-1 inside each slot m (Theorem 4.2)
          for (let m = 0; m < n1; m++) {
            const rootM = (etaW * powMod(omegaN1, BigInt(m), Q)) % Q;
            const Am = new Array(n2).fill(0n), Bm = new Array(n2).fill(0n);
            for (let j = 0; j < n2; j++) {
              for (let i = 0; i < n1; i++) {
                const rp = powMod(rootM, BigInt(i), Q);
                Am[j] = (Am[j] + Arev[i * n2 + j] * rp) % Q;
                Bm[j] = (Bm[j] + Bpol[i * n2 + j] * rp) % Q;
              }
            }
            for (let j1 = 0; j1 < n2; j1++) {
              for (let j2 = 0; j2 < n2; j2++) {
                const idx = j1 + j2;
                const val = (Am[j1] * Bm[j2]) % Q;
                if (idx < n2) slotAccum[m][idx] = (slotAccum[m][idx] + val) % Q;
                else slotAccum[m][idx - n2] = (slotAccum[m][idx - n2] + val * rootM) % Q;
              }
            }
          }
        }

        const invN1 = powMod(BigInt(n1), Q - 2n, Q);
        for (let j = 0; j < n2; j++) {
          for (let i = 0; i < n1; i++) {
            let sum = 0n;
            for (let m = 0; m < n1; m++) {
              sum = (sum + slotAccum[m][j] * powMod(omegaN1, BigInt(posMod(-i * m, n1)), Q)) % Q;
            }
            const invEtaI = powMod(powMod(etaW, BigInt(i), Q), Q - 2n, Q);
            Schan[w][i * n2 + j] = (((sum * invN1) % Q) * invEtaI) % Q;
          }
        }
      }

      const invK = powMod(BigInt(kDeg), Q - 2n, Q);
      for (let j0 = 0; j0 < nOrb; j0++) {
        for (let r0 = 0; r0 < kDeg; r0++) {
          let val = 0n;
          for (let w = 0; w < kDeg; w++) {
            val = (val + Schan[w][j0] * powMod(zetaK, BigInt(posMod(-w * r0, kDeg)), Q)) % Q;
          }
          const phiIdx = (j0 + r0 * cFrobUse * nOrb) % Number(d);
          resPerPrime[sIdx][phiIdx] = (val * invK) % Q;
        }
      }
    }

    // Reconstruct every shift modulo p via 3-prime Explicit-CRT RNS (asserting float64 == packed 2-byte Q4.12)
    const out = new Array(Number(d));
    for (let idx = 0; idx < Number(d); idx++) {
      const rVec = [resPerPrime[0][idx], resPerPrime[1][idx], resPerPrime[2][idx]];
      const vFloat = explicitCRTRNSModP(rVec, false, crtCancel);
      const vQ412 = explicitCRTRNSModP(rVec, true, crtCancel);
      assert.strictEqual(vQ412, vFloat);
      out[idx] = vFloat;
    }
    return out;
  }

  // Direct Gaussian period for oracle comparison
  const TH = (x) => {
    let s = [0n, 0n, 0n], wp = 1n;
    for (let m = 0; m < Number(d); m++) {
      s = addF3(s, powF3(x, wp));
      wp = (wp * omega) % r;
    }
    assert.strictEqual(s[1], 0n);
    assert.strictEqual(s[2], 0n);
    return s[0];
  };

  // Check Theorems 3.1 & 3.2 with 3-prime Explicit-CRT RNS on L=1
  const alpha = 777n, beta = 313n;
  const Cdirect = [];
  for (let j = 0; j < Number(d); j++) {
    const ej = mod(alpha + beta * aSecret * powMod(omega, BigInt(j), r), r);
    Cdirect.push(TH(powF3(g, ej)));
  }
  const Crns = evalMultiShiftFrobeniusHybridRNS(alpha, beta, [{ lam: 1n, coeff: 1n }]);
  assert.deepStrictEqual(Crns, Cdirect);

  // Proposition 3.3: Montgomery R_M^{-2} zero-cost Explicit-CRT cancellation
  // Leaving both primal normal and trace-dual leaves scaled by R_M = 2^64 mod p (skipping per-leaf from_mont)
  // preserves the centered lift bound (p-1)/2 and cancels at zero runtime cost via pre-multiplied (M_s, Q_CRT)*R_M^{-2} mod p.
  {
    const Rmont = powMod(2n, 64n, p);
    const Rmont2 = mod(Rmont * Rmont, p);
    assert(Rmont !== 1n && Rmont2 !== 1n, 'Expected nontrivial Montgomery scale R_M = 2^64 mod 701');
    const RmontInv2 = powMod(Rmont2, p - 2n, p);
    assert.strictEqual(mod(Rmont2 * RmontInv2, p), 1n);
    const CmontUncancelled = evalMultiShiftFrobeniusHybridRNS(alpha, beta, [{ lam: 1n, coeff: 1n }], {
      montScale: Rmont, crtCancel: 1n,
    });
    assert.deepStrictEqual(CmontUncancelled, Cdirect.map((v) => mod(v * Rmont2, p)));
    const CmontCancelled = evalMultiShiftFrobeniusHybridRNS(alpha, beta, [{ lam: 1n, coeff: 1n }], {
      montScale: Rmont, crtCancel: RmontInv2,
    });
    assert.deepStrictEqual(CmontCancelled, Cdirect);
  }
  console.log('PASSED Thms 3.1 & 3.2 + Prop 3.3 [3-prime Explicit-CRT RNS + Q4.12 + Mont R_M^{-2}]: Matched 27/27 shifts on k=3, p=701, odd d=27.');

  // Lemma 3.8: Signed-digit even-k comb using free cyclotomic inversion x^{-1} = sigma^{k/2}(x) = [x0, -x1]
  // Demonstrates centering e in [-(r-1)/2, (r-1)/2] via free negation so the top window strictly fits in 2^{b_top - 1} entries
  // (on r=13 with b=2, W=2, b_top=2, uncentered e=11 would carry to d1=3 > 2^{b_top-1}=2, whereas centered |e|<=6 fits cleanly).
  {
    for (const [pk, r2] of [[43n, 11n], [103n, 13n]]) {
      assert.strictEqual(pk % 12n, 7n); // p = 3 mod 4 => F_{p^2} = F_p[u]/(u^2 + 1)
      assert.strictEqual((pk + 1n) % r2, 0n);
      const { mul2, conj2, pow2 } = makeFp2(pk, -1n);
      let g2 = [1n, 0n];
      for (let t = 2n; t < pk; t++) {
        const cand = pow2([t, 1n], (pk * pk - 1n) / r2);
        if (cand[0] !== 1n || cand[1] !== 0n) { g2 = cand; break; }
      }
      assert(g2[0] !== 1n || g2[1] !== 0n, 'Failed to find nontrivial generator g2 in signed-comb test');
      assert.deepStrictEqual(pow2(g2, r2), [1n, 0n]);
      assert.deepStrictEqual(mul2(g2, conj2(g2)), [1n, 0n]); // free cyclotomic inversion
      // Signed 2-bit comb (b=2, W=2, b_top=2): only 2^{b-1}=2 non-identity entries per window {1, 2}
      const posTbl = [
        [[1n, 0n], g2, mul2(g2, g2)],
        [[1n, 0n], pow2(g2, 4n), pow2(g2, 8n)],
      ];
      for (let e = 0n; e < r2; e++) {
        // Center e into [-(r-1)/2, (r-1)/2] using free inversion x^{-1} = sigma^{k/2}(x)
        const neg = e > (r2 - 1n) / 2n;
        const eAbs = neg ? (r2 - e) : e;
        let d0 = Number(eAbs % 4n), carry = 0n;
        if (d0 === 3) { d0 = -1; carry = 1n; }
        const d1 = Number((eAbs / 4n) + carry);
        assert(d1 >= 0 && d1 <= 2, `top window overflow on r=${r2}, e=${e}: d1=${d1}`);
        const term = (wIdx, dig) => {
          if (dig === 0) return [1n, 0n];
          const pt = posTbl[wIdx][Math.abs(dig)];
          return dig > 0 ? pt : conj2(pt);
        };
        const prod = mul2(term(0, d0), term(1, d1));
        const got = neg ? conj2(prod) : prod;
        assert.deepStrictEqual(got, pow2(g2, e));
      }
    }
    // Lemma 3.8: Signed base-u Frobenius comb recoding on BLS12 (u^4 === u^2 - 1 mod r):
    // Verify exhaustively across positive/negative, even/odd u in {+-7, +-8, +-10, +-11} that carry-folding
    // fits strictly inside a single (floor(|u|/2) + 1)-entry non-identity table per base.
    for (const u of [7, 8, 10, 11, -7, -8, -10, -11]) {
      const rU = u ** 4 - u ** 2 + 1;
      const half = Math.floor(Math.abs(u) / 2);
      let maxDig = 0;
      for (let e0 = 0; e0 < rU; e0++) {
        const eSigned = e0 > (rU - 1) / 2 ? e0 - rU : e0;
        const neg = eSigned < 0;
        let cur = neg ? -eSigned : eSigned;
        const digs = [0, 0, 0, 0];
        for (let i = 0; i < 4; i++) {
          const q = Math.round(cur / u);
          digs[i] = cur - q * u;
          cur = q;
        }
        // Fold carry * u^4 === carry * (u^2 - 1) mod r
        digs[2] += cur;
        digs[0] -= cur;
        for (let i = 0; i < 4; i++) if (Math.abs(digs[i]) > maxDig) maxDig = Math.abs(digs[i]);
        const rec = (((digs[0] + digs[1] * u + digs[2] * u * u + digs[3] * u * u * u) * (neg ? -1 : 1)) % rU + rU) % rU;
        assert.strictEqual(rec, e0, `BLS12 base-u Frobenius comb mismatch for u=${u}, e=${e0}`);
      }
      assert(maxDig <= half + 1, `BLS12 base-u comb exceeded floor(|u|/2)+1 on u=${u}: maxDig=${maxDig}`);
    }
    console.log('PASSED Lemma 3.8 [signed comb]: Free inversion + centered top-window recoding verified on mu_11 (11/11), mu_13 (13/13) & BLS12 base-u carry-folding (u in {+-7,+-8,+-10,+-11}).');
  }

  // Theorem 3.5(1): Universal even-d mirror involutions across C_4 diagonals, P_3 shared-vertex, and K_{1,1} within-tile
  {
    const rEv = 61n, dEv = 6n, wEv = 48n, halfD = dEv / 2n;
    assert.strictEqual(powMod(wEv, halfD, rEv), rEv - 1n);
    const a1 = 17n, a2 = 29n, b1 = 5n, b2 = 41n, aSec = 37n;
    let c4SameIndexTuples = 0, p3Fixed = 0;
    for (let j1 = 0n; j1 < dEv; j1++) {
      for (let j2 = 0n; j2 < dEv; j2++) {
        for (let t = 0n; t < dEv; t++) {
          // (a) C_4 diagonal mirror involution: (j1, j2, t) <-> (j2 + t + d/2, j1 - t + d/2, t)
          const c4Map = (x1, x2, xt) => [mod(x2 + xt + halfD, dEv), mod(x1 - xt + halfD, dEv), xt];
          const [m1, m2, mt] = c4Map(j1, j2, t);
          assert.deepStrictEqual(c4Map(m1, m2, mt), [j1, j2, t], 'C_4 mirror map must be an involution');
          if (m1 === j1 && m2 === j2) c4SameIndexTuples++;
          const lhsC4 = mod(a1 + b1 * aSec * powMod(wEv, j1, rEv) - powMod(wEv, t, rEv) * (a2 + b2 * aSec * powMod(wEv, j2, rEv)), rEv);
          const rhsC4 = mod(a1 + b2 * aSec * powMod(wEv, m1, rEv) - powMod(wEv, mt, rEv) * (a2 + b1 * aSec * powMod(wEv, m2, rEv)), rEv);
          assert.strictEqual(lhsC4, rhsC4);

          // (b) P_3 shared-vertex & K_{1,1} within-tile mirror involution: (j1, j2, t) <-> (j1 - t + d/2, j2 + t + d/2, -t)
          const p3Map = (x1, x2, xt) => [mod(x1 - xt + halfD, dEv), mod(x2 + xt + halfD, dEv), mod(-xt, dEv)];
          const [p1, p2, pt] = p3Map(j1, j2, t);
          assert.deepStrictEqual(p3Map(p1, p2, pt), [j1, j2, t], 'P_3/K_{1,1} mirror map must be an involution');
          if (p1 === j1 && p2 === j2 && pt === t) p3Fixed++;
          for (const [bx, by] of [[b1, b2], [b1, b1]]) {
            const lhsP = mod((a1 + bx * aSec * powMod(wEv, j1, rEv)) - powMod(wEv, t, rEv) * (a1 + by * aSec * powMod(wEv, j2, rEv)), rEv);
            const rhsP = mod((a1 + bx * aSec * powMod(wEv, p1, rEv)) - powMod(wEv, pt, rEv) * (a1 + by * aSec * powMod(wEv, p2, rEv)), rEv);
            const scale = mod(-powMod(wEv, pt, rEv), rEv);
            assert.strictEqual(rhsP, mod(scale * lhsP, rEv));
          }
        }
      }
    }
    assert.strictEqual(c4SameIndexTuples, Number(dEv * dEv), 'C_4 mirror same-index tuple count (j1 = j2 + t + d/2)');
    assert.strictEqual(p3Fixed, Number(dEv * dEv), 'P_3 mirror fixed-point count (t = d/2)');
    // Verify a planted zero-collision mirror pair (lhsC4 === 0n => rhsC4 === 0n)
    const a2Planted = mod(powMod(wEv, mod(-2n, dEv), rEv) * (a1 + b1 * aSec * powMod(wEv, 1n, rEv)) - b2 * aSec * powMod(wEv, 4n, rEv), rEv);
    assert.strictEqual(mod(a1 + b1 * aSec * powMod(wEv, 1n, rEv) - powMod(wEv, 2n, rEv) * (a2Planted + b2 * aSec * powMod(wEv, 4n, rEv)), rEv), 0n);
    assert.strictEqual(mod(a1 + b2 * aSec * powMod(wEv, mod(4n + 2n + halfD, dEv), rEv) - powMod(wEv, 2n, rEv) * (a2Planted + b1 * aSec * powMod(wEv, mod(1n - 2n + halfD, dEv), rEv)), rEv), 0n);
    console.log('PASSED Thm 3.5(1): Universal even-d mirror involutions verified exhaustively (216/216 tuples, fixed-point/same-index loci & zero-collision pair) across C_4, P_3, and K_{1,1}.');
  }

  // Lemma 3.9: Comb-Powered Frobenius Direct Torsor-BSGS (m' = ceil(sqrt(d/k)) = 3 vs 6, ZERO variable-base exponentiations)
  const eqF3 = (x, y) => x[0] === y[0] && x[1] === y[1] && x[2] === y[2];
  function canonGalF3(x) {
    const f1 = frobF3(x), f2 = frobF3(f1);
    const s0 = x.join(','), s1 = f1.join(','), s2 = f2.join(',');
    return s0 < s1 ? (s0 < s2 ? s0 : s2) : (s1 < s2 ? s1 : s2);
  }
  function combFrobTorsorBSGS(al1In, be1In, j1In, al2In, be2In, j2In) {
    const m = Math.ceil(Math.sqrt(nOrb)); // ceil(sqrt(d/k)) = 3 (vs ceil(sqrt(d)) = 6)
    const wj1 = powMod(omega, j1In, r);
    const wj2 = powMod(omega, j2In, r);
    const baby = new Map();
    let ws = 1n;
    for (let s = 0; s < m; s++) {
      const u2s = mulF3(combPow(combG, 5, mod(al2In * ws, r)), combPow(combZ, 5, mod(be2In * wj2 * ws, r)));
      const key = canonGalF3(u2s);
      if (!baby.has(key)) baby.set(key, []);
      baby.get(key).push({ s, elem: u2s });
      ws = mod(ws * omega, r);
    }
    const giantStep = powMod(omega, d - BigInt(m % Number(d)), r);
    let wtm = 1n;
    for (let t = 0; t < m; t++) {
      const u1t = mulF3(combPow(combG, 5, mod(al1In * wtm, r)), combPow(combZ, 5, mod(be1In * wj1 * wtm, r)));
      const key = canonGalF3(u1t);
      if (baby.has(key)) {
        for (const { s, elem } of baby.get(key)) {
          let cur = elem, pPow = 1n;
          for (let t0 = 0; t0 < kDeg; t0++) {
            if (eqF3(u1t, cur)) return mod(powMod(omega, BigInt(t * m + s), r) * pPow, r);
            cur = frobF3(cur);
            pPow = mod(pPow * p, r);
          }
        }
      }
      wtm = mod(wtm * giantStep, r);
    }
    return null;
  }

  const al2 = 303n, be1 = 202n, be2 = 404n, j1 = 5n, j2 = 11n;
  const hTrue = powMod(omega, 19n, r);
  const e2True = mod(al2 + aSecret * be2 * powMod(omega, j2, r), r);
  const al1 = mod(hTrue * e2True - aSecret * be1 * powMod(omega, j1, r), r);

  // Exhaustively verify Comb-Powered Frobenius Direct Torsor-BSGS for ALL 27/27 elements h in H
  for (let u = 0; u < Number(d); u++) {
    const hu = powMod(omega, BigInt(u), r);
    const alU = mod(hu * e2True - aSecret * be1 * powMod(omega, j1, r), r);
    assert.strictEqual(combFrobTorsorBSGS(alU, be1, j1, al2, be2, j2), hu);
  }
  assert.strictEqual(combFrobTorsorBSGS(12345n, be1, j1, al2, be2, j2), null);
  const hRec = combFrobTorsorBSGS(al1, be1, j1, al2, be2, j2);
  assert.strictEqual(hRec, hTrue);
  const numA = mod(hRec * al2 - al1, r);
  const denA = mod(be1 * powMod(omega, j1, r) - hRec * be2 * powMod(omega, j2, r), r);
  const aRec = mod(numA * powMod(denA, r - 2n, r), r);
  assert.strictEqual(aRec, aSecret);
  assert.deepStrictEqual(powF3(g, aRec), z);
  console.log(`PASSED Lemma 3.9: Comb-Powered Frobenius Direct Torsor-BSGS verified 27/27 h in H (m'=3, 0 var-base exps) & recovered a=${aRec}.`);

  // Live Single-Tile (K_{1,1}: M=1, F=2) End-to-End DLP Recovery via 3-Prime RNS + Comb-Frobenius BSGS
  {
    const beSingle = 555n, jS1 = 3n, jS2 = 14n, tS = 7n;
    const wt = powMod(omega, tS, r);
    const wjS1 = powMod(omega, jS1, r), wjS2 = powMod(omega, jS2, r);
    // Pick alSingle so e_{jS1} == omega^{tS} * e_{jS2} inside ONE SINGLE TILE
    const alSingle = mod(beSingle * aSecret * mod(wt * wjS2 - wjS1, r) * powMod(mod(1n - wt, r), r - 2n, r), r);
    // Explicitly verify Proposition 3.6(2) exact coset membership:
    //   (alpha / (beta * a)) * H == ((v - u) / (u - 1)) * H  <=>  ((beta * a) / alpha) * H == ((u - 1) / (v - u)) * H
    //   where u = omega^{tS}, v = omega^{jS1 - jS2} in H \ {1}
    const uK11 = wt;
    const vK11 = powMod(omega, mod(jS1 - jS2, d), r);
    const lhsCoset = powMod(mod(alSingle * powMod(mod(beSingle * aSecret, r), r - 2n, r), r), d, r);
    const rhsCoset = powMod(mod(mod(vK11 - uK11, r) * powMod(mod(uK11 - 1n, r), r - 2n, r), r), d, r);
    assert.strictEqual(lhsCoset, rhsCoset, 'Prop 3.6(2) exact K_{1,1} coset identity violated');
    const tileVals = evalMultiShiftFrobeniusHybridRNS(alSingle, beSingle, [{ lam: 1n, coeff: 1n }]);
    assert.strictEqual(tileVals[Number(jS1)], tileVals[Number(jS2)]);
    const hSingle = combFrobTorsorBSGS(alSingle, beSingle, jS1, alSingle, beSingle, jS2);
    assert.strictEqual(hSingle, wt);
    const aSingle = mod(mod((hSingle - 1n) * alSingle, r) * powMod(mod(beSingle * (wjS1 - hSingle * wjS2), r), r - 2n, r), r);
    assert.strictEqual(aSingle, aSecret);
    console.log(`PASSED Prop 3.6 [Single-Tile K_{1,1}]: 1-tile within-tile collision recovered exact secret a=${aSingle} via 3-prime RNS.`);
  }

  // End-to-End Theorem 4.2 (multi-shift spectral accumulation) + Algorithm 2 / Remark 4.5 (DP-free Las Vegas escalation)
  {
    const tileSpecs = [
      { al: al1, be: be1 },
      { al: al2, be: be2 },
      { al: 919n, be: 613n },
      { al: 1201n, be: 857n },
    ];
    const allShifts = [
      { lam: 13n, coeff: 29n },
      { lam: 97n, coeff: 113n },
      { lam: 251n, coeff: 419n },
      { lam: 509n, coeff: 641n },
    ];
    const f4Tile0 = evalMultiShiftFrobeniusHybridRNS(al1, be1, allShifts);
    const f4Tile1 = evalMultiShiftFrobeniusHybridRNS(al2, be2, allShifts);
    // Verify multi-shift RNS spectral accumulation matches oracle sum_l c_l * T_H(g^{lam_l * e}) identically
    const oracle4 = mod(
      allShifts.reduce((acc, { lam, coeff }) => acc + coeff * TH(powF3(g, mod(lam * e2True, r))), 0n),
      p
    );
    assert.strictEqual(f4Tile0[Number(j1)], oracle4);
    assert.strictEqual(f4Tile1[Number(j2)], oracle4);

    // Algorithm 2 / Remark 4.5 genuine Las Vegas escalation verification:
    // (a) Verify escalation state machine with real >6*F_max flood abort, clean-miss re-randomization at fixed L,
    //     and b_esc^2 * L <= L_BSGS clamping (avoiding an undershoot penultimate step).
    {
      const bEsc = 2, Lbsgs = 10, Fmax = 5;
      const trace = [];
      let L = 1;
      // Round 1 (L=1): flooded (31 > 6*5=30) -> escalate L=2
      // Round 2 (L=2): clean miss (3 <= 30)  -> stay at L=2 (do NOT escalate)
      // Round 3 (L=2): flooded (31 > 30)     -> bEsc^2*L = 8 <= 10 => L=4
      // Round 4 (L=4): flooded (31 > 30)     -> bEsc^2*L = 16 > 10 => clamp straight to L_BSGS=10
      // Round 5 (L=10): clean miss (0 <= 30) -> re-randomize at L=10
      const syntheticVerifs = [31, 3, 31, 31, 0];
      for (const verifs of syntheticVerifs) {
        trace.push(L);
        if (verifs > 6 * Fmax) {
          if (L < Lbsgs) L = (bEsc * bEsc * L <= Lbsgs) ? (bEsc * L) : Lbsgs;
        }
      }
      assert.deepStrictEqual(trace, [1, 2, 2, 4, 10], 'Algorithm 2 escalation/clamping state machine mismatch (b_esc=2)');
      // Also verify b_esc = 4 escalation ladder & clamping (Remark 4.5: 1 -> 4 -> 4 [clean miss] -> 16 -> 71 [clamp since 16*16 > 71])
      const bEsc4 = 4, Lbsgs4 = 71;
      const trace4 = [];
      let L4 = 1;
      for (const verifs of [31, 2, 31, 31, 31, 0]) {
        trace4.push(L4);
        if (verifs > 6 * Fmax) {
          if (L4 < Lbsgs4) L4 = (bEsc4 * bEsc4 * L4 <= Lbsgs4) ? (bEsc4 * L4) : Lbsgs4;
        }
      }
      assert.deepStrictEqual(trace4, [1, 4, 4, 16, 71, 71], 'Algorithm 2 escalation/clamping state machine mismatch (b_esc=4)');
    }
    // (b) Live DP-free 3-prime RNS multi-shift escalation loop exercising ALL three Algorithm 2 transitions:
    //     Round 1 (L=1): simulated adversarial 1-bucket flood (>6*Fmax) -> escalates L=1 -> 2 (bEsc^2*1 <= 4)
    //     Round 2 (L=2): clean non-flooded miss on fresh non-colliding tiles -> re-randomizes at SAME L=2
    //     Round 3 (L=2): simulated flood (>6*Fmax) -> clamps straight to L_BSGS=4 (since bEsc^2*2 = 8 > 4)
    //     Round 4 (L=4): genuine 4-shift 3-prime RNS (all d fingerprints, zero DP) + Comb-Frobenius BSGS recovers aSecret
    const tileSpecsCleanMiss = [
      { al: 4123n, be: 917n },
      { al: 8821n, be: 1453n },
    ];
    let recoveredA = null;
    const roundTrace = [];
    const FmaxSim = 4, bEscLive = 2, LbsgsLive = 4;
    let Lcur = 1;
    let roundIdx = 0;
    while (recoveredA === null && roundIdx < 6) {
      roundIdx++;
      roundTrace.push(Lcur);
      const shiftsL = allShifts.slice(0, Lcur);
      const simulateFlood = (roundIdx === 1 || roundIdx === 3);
      const activeTiles = (roundIdx === 2) ? tileSpecsCleanMiss : tileSpecs;

      const fpTable = new Map();
      let stage2Checks = 0;
      let flooded = false;
      for (let ti = 0; ti < activeTiles.length && !flooded; ti++) {
        const vals = evalMultiShiftFrobeniusHybridRNS(activeTiles[ti].al, activeTiles[ti].be, shiftsL);
        for (let j = 0; j < Number(d); j++) {
          // On Rounds 1 & 3 inject an adversarial 1-bucket collision flood to trigger real >6*Fmax abort
          const y = simulateFlood ? 0n : vals[j];
          const bucket = fpTable.get(y);
          if (bucket !== undefined) {
            for (const prev of bucket) {
              if (prev.ti === ti) continue;
              stage2Checks++;
              if (stage2Checks > 6 * FmaxSim) { flooded = true; break; }
              const t1 = activeTiles[ti], t2 = activeTiles[prev.ti];
              const hCand = combFrobTorsorBSGS(t1.al, t1.be, BigInt(j), t2.al, t2.be, BigInt(prev.j));
              if (hCand !== null) {
                const den = mod(t1.be * powMod(omega, BigInt(j), r) - hCand * t2.be * powMod(omega, BigInt(prev.j), r), r);
                if (den !== 0n) {
                  const aCand = mod(mod(hCand * t2.al - t1.al, r) * powMod(den, r - 2n, r), r);
                  if (eqF3(powF3(g, aCand), z)) {
                    recoveredA = aCand;
                    break;
                  }
                }
              }
            }
            if (recoveredA !== null || flooded) break;
            bucket.push({ ti, j });
          } else {
            fpTable.set(y, [{ ti, j }]);
          }
        }
        if (recoveredA !== null) break;
      }
      if (roundIdx === 2) {
        assert(!flooded && recoveredA === null, 'Round 2 must be a clean non-flooded miss');
      }
      if (flooded && Lcur < LbsgsLive) {
        Lcur = (bEscLive * bEscLive * Lcur <= LbsgsLive) ? (bEscLive * Lcur) : LbsgsLive;
      }
      // On clean non-flooded miss (Round 2), Algorithm 2 intentionally keeps Lcur unchanged and re-randomizes
    }
    assert.strictEqual(recoveredA, aSecret);
    assert.deepStrictEqual(roundTrace, [1, 2, 2, 4], `Algorithm 2 live round trace mismatch: ${roundTrace}`);
    console.log(`PASSED Thm 4.2 + Rem 4.5: Multi-shift 3-prime RNS + DP-free Algorithm 2 escalation (flood abort -> clean-miss stay -> clamp to L_BSGS=4, trace [${roundTrace.join(',')}]) recovered a=${recoveredA}.`);

    // Verify nontrivial Frobenius exponent kappa = 2 (mod 3) directly through evalMultiShiftFrobeniusHybridRNS
    {
      const omegaAlt = powMod(omega, 2n, r);
      let cFrobAlt = 0;
      for (let c = 1; c < kDeg; c++) {
        if (powMod(omegaAlt, BigInt(c * nOrb), r) === p % r) { cFrobAlt = c; break; }
      }
      assert.strictEqual(cFrobAlt, 2, 'Expected nontrivial cFrob = 2 mod 3');
      const cBarAlt = 2; // 2*2 = 4 === 1 (mod 3)
      const alT = 137n, beT = 251n;
      const gotAlt = evalMultiShiftFrobeniusHybridRNS(alT, beT, [{ lam: 1n, coeff: 1n }], {
        omega: omegaAlt, cFrob: cFrobAlt, cBar: cBarAlt,
      });
      for (let j = 0; j < Number(d); j++) {
        const eJ = mod(alT + beT * aSecret * powMod(omegaAlt, BigInt(j), r), r);
        assert.strictEqual(gotAlt[j], TH(powF3(g, eJ)), `Nontrivial kappa=2 (mod 3) mismatch at shift j=${j}`);
      }
    }

    // Stress-test packed 2-byte signed Int16Array Q4.12 (t=9, 15) and Q5.11 (t=16, 24, 31) Explicit-CRT
    // right at the tight Condition (1) boundary |C| <= (1/4 - 1e-3) * Q_CRT, PLUS worst-case half-integer
    // quantization drift and 62-bit prime RNS (zero Int16 overflow, exact BigInt match)
    {
      const q31 = [
        65521n, 65519n, 65497n, 65479n, 65449n, 65447n, 65437n, 65423n,
        65419n, 65413n, 65407n, 65393n, 65381n, 65371n, 65357n, 65353n,
        65327n, 65323n, 65309n, 65293n, 65287n, 65269n, 65267n, 65257n,
        65239n, 65213n, 65203n, 65183n, 65179n, 65173n, 65171n,
      ];
      assert(q31.every(isPrime64), 'Fixed-point RNS stress primes q31 must all be prime');
      const pTest = 1000000007n;
      const runFixedPointStress = (qs, fracBits, minExpectedPeak) => {
        const scale = 1 << fracBits; // 4096 for Q4.12, 2048 for Q5.11
        const tTest = qs.length;
        const Qtot = qs.reduce((a, b) => a * b, 1n);
        const QmodPTest = Qtot % pTest;
        const meta = qs.map((q) => {
          const Ms = Qtot / q;
          return { q, MsModP: Ms % pTest, invMs: powMod(Ms % q, q - 2n, q) };
        });
        const maxC = (Qtot / 4n) - (Qtot / 1000n); // tight near Q/4 boundary (1-bit RNS guard)
        // True simultaneous adversarial construction:
        //   Set y_s = (q_s - 1)/2 for s < t-1, and explicitly tune y_{t-1} so BOTH:
        //   (i) sum y_s / q_s hits peak magnitude (~(t-1)/2 + 0.249 -> ~29,692 / 32,767 at Q4.12 t=15), AND
        //   (ii) advC lies right near +0.249 * Q (simultaneously stressing Int16 ceiling & |C| ~= Q/4 boundary).
        let advSum = 0n;
        for (let s = 0; s < tTest - 1; s++) {
          const Ms = Qtot / meta[s].q;
          advSum += ((meta[s].q - 1n) / 2n) * Ms;
        }
        const qLast = meta[tTest - 1].q;
        const Mlast = Qtot / qLast;
        let baseC = mod(advSum, Qtot);
        if (baseC > Qtot / 2n) baseC -= Qtot;
        const targetC = (Qtot * 248n) / 1000n; // +0.248 * Q (right below maxC = 0.249 * Q)
        let yLast = (targetC - baseC) / Mlast;
        if (yLast > (qLast - 1n) / 2n) yLast -= qLast;
        if (yLast < -(qLast - 1n) / 2n) yLast += qLast;
        let advC = mod(advSum + yLast * Mlast, Qtot);
        if (advC > Qtot / 2n) advC -= Qtot;
        assert(advC > (Qtot * 24n) / 100n && advC <= maxC, `adversarial advC not near +Q/4 at t=${tTest}`);
        // Construct true worst-case half-integer quantization-drift input: place every y_s/q strictly ABOVE
        // the odd half-integer mOdd/(2*scale) so every term rounds UP (+~0.5/scale), pushing +driftC TOWARD k + 0.5
        let driftSum = 0n;
        for (let s = 0; s < tTest - 1; s++) {
          const q = meta[s].q;
          const mOdd = 2n * BigInt(Math.floor(scale * 0.45)) + 1n; // odd multiple near +0.45*q
          const yDrift = (mOdd * q) / BigInt(2 * scale) + 1n;
          assert(2n * BigInt(scale) * yDrift > mOdd * q, `yDrift not strictly above half-integer at t=${tTest}`);
          driftSum += yDrift * (Qtot / q);
        }
        let driftBase = mod(driftSum, Qtot);
        if (driftBase > Qtot / 2n) driftBase -= Qtot;
        let yLastDrift = (targetC - driftBase) / Mlast;
        if (yLastDrift > (qLast - 1n) / 2n) yLastDrift -= qLast;
        if (yLastDrift < -(qLast - 1n) / 2n) yLastDrift += qLast;
        let driftC = mod(driftSum + yLastDrift * Mlast, Qtot);
        if (driftC > Qtot / 2n) driftC -= Qtot;
        assert(driftC > (Qtot * 24n) / 100n && driftC <= maxC, `driftC not near +Q/4 at t=${tTest}`);

        const testVals = [0n, 1n, -1n, maxC, -maxC, maxC / 2n, -(maxC / 2n), (maxC * 99n) / 100n, -(maxC * 99n) / 100n, advC, -advC, driftC, -driftC];
        let peakAbsAcc = 0;
        const scaleBig = BigInt(scale);
        const exactRoundQ = (ys, q) => {
          const num = ys * scaleBig;
          return Number((num >= 0n ? (num + q / 2n) : (num - q / 2n)) / q);
        };
        for (const C of testVals) {
          // Test BOTH exact arbitrary-precision quantization AND IEEE-754 float64 hardware quantization
          for (const useFloat64 of [false, true]) {
            const accI16 = new Int16Array(1);
            let sumModP = 0n;
            let exactFracSum = 0;
            for (let s = 0; s < tTest; s++) {
              const { q, MsModP, invMs } = meta[s];
              const rs = mod(C, q);
              let ys = (rs * invMs) % q;
              if (ys > q / 2n) ys -= q;
              const termQ = useFloat64 ? Math.round((Number(ys) / Number(q)) * scale) : exactRoundQ(ys, q);
              exactFracSum += Number(ys) / Number(q);
              const nextVal = accI16[0] + termQ;
              assert(nextVal >= -32768 && nextVal <= 32767, `Int16Array Q${16 - fracBits}.${fracBits} overflow at t=${tTest}: ${nextVal}`);
              accI16[0] = nextVal;
              if (Math.abs(nextVal) > peakAbsAcc) peakAbsAcc = Math.abs(nextVal);
              sumModP = mod(sumModP + mod(ys, pTest) * MsModP, pTest);
            }
            if (C === driftC && !useFloat64) {
              const driftErr = (accI16[0] / scale) - exactFracSum;
              assert(driftErr > (0.8 * (tTest - 1)) / (2 * scale), `Expected adverse positive drift toward +0.5 at t=${tTest}, got ${driftErr}`);
            }
            const kq = BigInt(Math.round(accI16[0] / scale));
            const rec = mod(sumModP - kq * QmodPTest, pTest);
            assert.strictEqual(rec, mod(C, pTest), `Int16Array Q${16 - fracBits}.${fracBits} (float64=${useFloat64}) mismatch at t=${tTest}`);
          }
        }
        assert(peakAbsAcc >= minExpectedPeak, `Int16Array Q${16 - fracBits}.${fracBits} stress peak too low at t=${tTest}: ${peakAbsAcc} < ${minExpectedPeak}`);
      };
      // Q4.12 (t <= 15): t=9 (peak ~17,400) & t=15 (peak ~29,692 / 32,767 right at |C| ~= 0.249*Q)
      runFixedPointStress(q31.slice(0, 9), 12, 17300);
      runFixedPointStress(q31.slice(0, 15), 12, 29500);
      // Q5.11 (16 <= t <= 31): t=16, 24, 31 (peak ~31,200 / 32,767 at t=31)
      runFixedPointStress(q31.slice(0, 16), 11, 15000);
      runFixedPointStress(q31.slice(0, 24), 11, 23000);
      runFixedPointStress(q31.slice(0, 31), 11, 30500);
      // 62-bit GPU-scale CRT primes (first 7 BLS12-184 Appendix A primes < 2^62) under Q4.12
      const q62Bls184 = APPENDIX_A_SETS.find((s) => s.curveId === 'bls12-184' && s.isHBM).primes;
      runFixedPointStress(q62Bls184, 12, 13200);
    }

    // Theorem 4.2 zero-entry sentinel check: F(1) = d * sum(c_l) mod p catches e_{u,v,j} = 0 mod r directly
    const jZero = 9n, beZero = 111n;
    const alZero = mod(-beZero * aSecret * powMod(omega, jZero, r), r);
    const zeroTile = evalMultiShiftFrobeniusHybridRNS(alZero, beZero, allShifts);
    const sentinel = mod(d * allShifts.reduce((acc, s) => acc + s.coeff, 0n), p);
    assert.strictEqual(zeroTile[Number(jZero)], sentinel);
    const aFromZero = mod(-alZero * powMod(mod(beZero * powMod(omega, jZero, r), r), r - 2n, r), r);
    assert.strictEqual(aFromZero, aSecret);

    // Corollary 4.4: Curve-Only Precomputation / Multi-Target Online Recovery (1 known-base entry + 1 target tile)
    const jKnown = 4n, alK = 888n, beK = 444n;
    const eKnown = mod(alK + beK * powMod(omega, jKnown, r), r); // known exponent using base g ONLY (independent of z)
    const hMT = powMod(omega, 13n, r);
    const jTarg = 8n, beTarg = 271n;
    const alTarg = mod(hMT * eKnown - aSecret * beTarg * powMod(omega, jTarg, r), r);
    const targTile = evalMultiShiftFrobeniusHybridRNS(alTarg, beTarg, [{ lam: 1n, coeff: 1n }]);
    assert.strictEqual(targTile[Number(jTarg)], TH(powF3(g, eKnown)));
    // Known-base vs target Comb-Frobenius BSGS (U2 = g^{eKnown} needs only 1 comb lookup per baby step)
    const hMTRec = combFrobTorsorBSGS(alTarg, beTarg, jTarg, eKnown, 0n, 0n);
    assert.strictEqual(hMTRec, hMT);
    const aMT = mod(mod(hMTRec * eKnown - alTarg, r) * powMod(mod(beTarg * powMod(omega, jTarg, r), r), r - 2n, r), r);
    assert.strictEqual(aMT, aSecret);
    console.log(`PASSED Thm 4.2 [zero-entry] & Cor 4.4 [curve-only precomp]: Sentinel F(1)=${sentinel} & 1-tile multi-target online recovery exact (a=${aMT}).`);
  }
}

// =========================================================================
// 2. EXTENDED ENGINE & BOUND VERIFICATIONS:
//    - Prop 3.3:    Sharpened O(k) Kummer sigma^2-eigenbasis conversion in F_{43^12}
//                   (sparse xi <=14, dense xi0+u <=19, arbitrary dense xi <=24),
//                   k=24 tower (<=36 muls; xi=u 25/25) & pure Kummer F_73[w]/(w^24-5) (<=24 muls),
//                   plus w^1-pivot Canon_Gal (<=6 / <=23 / <=53 muls)
//    - Thm 3.2:     Genuine 3-level split n = n1a * n1b * n2 with prime cyclic Rader-4 NTT (n1b=5),
//                   padded 3-smooth Rader-12/24, pure non-smooth prime-n linear NTT folding (n1=1, P=32),
//                   and k=9 kappa!=kappa_bar
//    - Rem 3.4:     Partial-Frobenius k_0 = gcd(k, d) < k invariance over F_{p^f}
//    - Thm 3.5(1):  Exact K_{1,1} coset multiplicity audit (odd d vs even d fixed points & zeta_6)
//    - Prop 3.6:    Character-moment hierarchy M_2 = T_3(H,1)-d, M_4 = N_4(H) >= M_2^2
//    - Prop 2.3 & Thm 4.2: Odd-d complex Parseval, exact zero-entry sentinel norm sum |eta_c - d|^2 = r*(d+1)
//                   & rho_zero bound, plus 128-bit lazy spectral GEMM
// =========================================================================
function verifyExtendedEngineAndBounds() {
  verifyKummer12AndCanonGal();
  verify3LevelRaderSplit();
  verifyK11MultiplicityAudit();
  verifyZeroSentinelNorm();
  verifyCharacterMomentHierarchy();
  verifyPaddedSmoothRader();
  verifyLazySpectralGemm();
  verifyKappaNeqKappaBar();
  verifyKummer24AndCanonGal3();
  verifyOddComplexParsevalAndSentinel();
  verifyNonSmoothPrimeN();
  verifyRemarkK0PartialFrob();
  verifySection5Obstructions();
}

module.exports = {
  verifyEngineAndRecovery,
  verifyExtendedEngineAndBounds,
};
