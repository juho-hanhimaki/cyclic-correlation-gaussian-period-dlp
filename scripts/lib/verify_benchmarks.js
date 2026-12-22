'use strict';

/**
 * Live blind pairing target-group DLP benchmarks (Section 7.1):
 *   1. 42.23-bit k=3 pairing DLP (p = 2,273,279, r = p^2+p+1, d = 12,288, n = 4,096):
 *      Online 1-slot Zig-Zag P_inf AND Freeze-and-Stream blind recoveries.
 *   2. 36.51-bit k=12 BLS12 full-stack DLP (u = 559, r = Phi_12(u), p = 53.17b, d = 3,120 = 12*4*5*13):
 *      Sharpened <=14-mul Kummer + centered signed-digit free-inv comb + 3-level Rader-4/P=32
 *      + 3-prime Q4.12 RNS + 1-slot Zig-Zag + m'=17 0-mul-trace BSGS + nontrivial kappa=11 check.
 */

const assert = require('assert');
const {
  mod, posMod, powMod, powModNum, isPrime64, inv3x3Num,
  findOrderRoot, makeRadix2NttBig, makeCyclicRader5,
} = require('./math');
const { buildKummer12 } = require('./verify_kummer');

// =========================================================================
// 1. LIVE MEDIUM-SCALE BLIND 42.23-BIT k=3 PAIRING TARGET-GROUP DLP
// =========================================================================
function verifyMediumScaleBlindDLP() {
  const tStart = Date.now();
  const p = 2273279;
  const pBig = BigInt(p);
  const rBig = pBig * pBig + pBig + 1n; // 5,167,799,685,121 (42.23 bits)
  const d = 12288, nOrb = 4096;
  assert(isPrime64(pBig) && isPrime64(rBig) && pBig % 6n === 5n);
  assert.strictEqual((rBig - 1n) % BigInt(d), 0n);

  // Irreducible x^3 + x + cIrr over F_p (exact 53-bit integer arithmetic since p^2 < 5.2e12 < 2^53)
  let cIrr = 0;
  for (let c = 1; c < 100; c++) {
    const mulP = (a, b) => {
      const t0 = a[0] * b[0], t1 = a[0] * b[1] + a[1] * b[0], t2 = a[0] * b[2] + a[1] * b[1] + a[2] * b[0];
      const t3 = a[1] * b[2] + a[2] * b[1], t4 = a[2] * b[2];
      let r0 = (t0 - c * t3) % p, r1 = (t1 - t3 - c * t4) % p, r2 = (t2 - t4) % p;
      return [r0 < 0 ? r0 + p : r0, r1 < 0 ? r1 + p : r1, r2 < 0 ? r2 + p : r2];
    };
    const powXP = (base, exp) => {
      let rP = [1, 0, 0], bP = base, eP = exp;
      while (eP > 0) { if (eP % 2 === 1) rP = mulP(rP, bP); bP = mulP(bP, bP); eP = Math.floor(eP / 2); }
      return rP;
    };
    const xp = powXP([0, 1, 0], p);
    if (xp[0] !== 0 || xp[1] !== 1 || xp[2] !== 0) {
      const xp2 = powXP(xp, p);
      const xp3 = powXP(xp2, p);
      if (xp3[0] === 0 && xp3[1] === 1 && xp3[2] === 0) { cIrr = c; break; }
    }
  }
  assert(cIrr > 0, 'Failed to find irreducible cubic x^3 + x + c over F_p');
  const mul3 = (a, b) => {
    const t0 = a[0] * b[0], t1 = a[0] * b[1] + a[1] * b[0], t2 = a[0] * b[2] + a[1] * b[1] + a[2] * b[0];
    const t3 = a[1] * b[2] + a[2] * b[1], t4 = a[2] * b[2];
    let r0 = (t0 - cIrr * t3) % p, r1 = (t1 - t3 - cIrr * t4) % p, r2 = (t2 - t4) % p;
    return [r0 < 0 ? r0 + p : r0, r1 < 0 ? r1 + p : r1, r2 < 0 ? r2 + p : r2];
  };
  const pow3Big = (a, e) => {
    let res = [1, 0, 0], b = a;
    while (e > 0n) { if (e & 1n) res = mul3(res, b); b = mul3(b, b); e >>= 1n; }
    return res;
  };
  const xp = pow3Big([0, 1, 0], pBig);
  const x2p = mul3(xp, xp);
  const frob3 = (a) => [
    (a[0] + a[1] * xp[0] + a[2] * x2p[0]) % p,
    (a[1] * xp[1] + a[2] * x2p[1]) % p,
    (a[1] * xp[2] + a[2] * x2p[2]) % p,
  ];
  const tr3 = (a) => { const f1 = frob3(a), f2 = frob3(f1); return (a[0] + f1[0] + f2[0]) % p; };

  let g = [1, 0, 0];
  for (let t = 1; t < 50; t++) {
    const cand = pow3Big([t, 1, 0], pBig - 1n);
    if (cand[0] !== 1 || cand[1] !== 0 || cand[2] !== 0) { g = cand; break; }
  }
  assert(g[0] !== 1 || g[1] !== 0 || g[2] !== 0, 'Failed to find nontrivial generator g (42.23b benchmark)');
  assert.deepStrictEqual(pow3Big(g, rBig), [1, 0, 0]);

  const omegaBig = findOrderRoot(d, rBig);
  const cFrob = powMod(omegaBig, BigInt(nOrb), rBig) === pBig ? 1 : 2;
  assert.strictEqual(powMod(omegaBig, BigInt(cFrob * nOrb), rBig), pBig % rBig, 'omega^{kappa*n} != p mod r');
  const cBar = cFrob === 1 ? 1 : 2;

  const th0 = [1, 1, 0], th1 = frob3(th0), th2 = frob3(th1);
  const Bmat = [[th0[0], th1[0], th2[0]], [th0[1], th1[1], th2[1]], [th0[2], th1[2], th2[2]]];
  const Binv = inv3x3Num(Bmat, p);
  const basisX = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
  const thArr = [th0, th1, th2];
  const Dmat = [0, 1, 2].map((v) => [0, 1, 2].map((j) => tr3(mul3(thArr[v], basisX[j]))));

  // Fixed-base 11-bit multi-window comb (W=4 => 3 F_{p^3}-muls/leaf)
  const buildComb = (base) => {
    const size = 1 << 11, tbls = [];
    for (let w = 0; w < 4; w++) {
      const step = pow3Big(base, 1n << BigInt(w * 11));
      const t0 = new Int32Array(size), t1 = new Int32Array(size), t2 = new Int32Array(size);
      let cur = [1, 0, 0];
      for (let v = 0; v < size; v++) { t0[v] = cur[0]; t1[v] = cur[1]; t2[v] = cur[2]; cur = mul3(cur, step); }
      tbls.push([t0, t1, t2]);
    }
    return tbls;
  };
  const combPow = (tbls, eBig) => {
    let r0 = 1, r1 = 0, r2 = 0, e = eBig;
    for (let w = 0; w < 4; w++) {
      const idx = Number(e & 2047n);
      e >>= 11n;
      if (idx !== 0) {
        const b0 = tbls[w][0][idx], b1 = tbls[w][1][idx], b2 = tbls[w][2][idx];
        const m0 = r0 * b0, m1 = r0 * b1 + r1 * b0, m2 = r0 * b2 + r1 * b1 + r2 * b0;
        const m3 = r1 * b2 + r2 * b1, m4 = r2 * b2;
        r0 = (m0 - cIrr * m3) % p; if (r0 < 0) r0 += p;
        r1 = (m1 - m3 - cIrr * m4) % p; if (r1 < 0) r1 += p;
        r2 = (m2 - m4) % p; if (r2 < 0) r2 += p;
      }
    }
    return [r0, r1, r2];
  };

  const aSecret = 3141592653589n;
  const z = pow3Big(g, aSecret);
  const combG = buildComb(g);
  const combZ = buildComb(z);
  for (const eTest of [0n, 1n, 2047n, 2048n, aSecret, rBig - 1n]) {
    assert.deepStrictEqual(combPow(combG, eTest), pow3Big(g, eTest), `42b combG mismatch at e=${eTest}`);
    assert.deepStrictEqual(combPow(combZ, eTest), pow3Big(z, eTest), `42b combZ mismatch at e=${eTest}`);
  }

  const wPows = new Array(nOrb);
  wPows[0] = 1n;
  for (let i = 1; i < nOrb; i++) wPows[i] = (wPows[i - 1] * omegaBig) % rBig;

  // 3 small 21-bit CRT primes (= 1 mod 12288), each << d*(p-1)^2 = 2^{55.82}, prod = 2^{62.75}
  const crtPrimes = [2052097, 1990657, 1892353];
  const Qprod = crtPrimes.reduce((a, b) => a * BigInt(b), 1n);
  assert(Qprod > BigInt(d) * (pBig - 1n) * (pBig - 1n));
  const QmodP = Number(Qprod % pBig);
  const rnsInfo = crtPrimes.map((Q) => {
    assert(isPrime64(BigInt(Q)) && (Q - 1) % d === 0);
    const Ms = Qprod / BigInt(Q);
    const invMs = Number(powMod(Ms % BigInt(Q), BigInt(Q - 2), BigInt(Q)));
    const psi = Number(findOrderRoot(d, BigInt(Q)));
    const zeta3 = powModNum(psi, nOrb, Q);
    const wN = powModNum(psi, 3, Q);
    const invWN = powModNum(wN, nOrb - 1, Q);
    const invN = powModNum(nOrb, Q - 2, Q);
    const inv3 = powModNum(3, Q - 2, Q);
    const etaTw = [], invEtaTw = [], gammaW = [];
    for (let w = 0; w < 3; w++) {
      gammaW.push(powModNum(zeta3, posMod(-w * cBar, 3), Q));
      const eta = powModNum(psi, (w * cBar) % d, Q);
      const invEta = powModNum(eta, Q - 2, Q);
      const fw = new Int32Array(nOrb), bw = new Int32Array(nOrb);
      let cf = 1, cb = 1;
      for (let i = 0; i < nOrb; i++) { fw[i] = cf; bw[i] = cb; cf = (cf * eta) % Q; cb = (cb * invEta) % Q; }
      etaTw.push(fw); invEtaTw.push(bw);
    }
    return { Q, MsModP: Number(Ms % pBig), invMs, zeta3, zeta3Inv: powModNum(zeta3, 2, Q), wN, invWN, invN, inv3, etaTw, invEtaTw, gammaW };
  });

  const bitRev = new Int32Array(nOrb);
  for (let i = 0; i < nOrb; i++) {
    let x = i, rv = 0;
    for (let b = 0; b < 12; b++) { rv = (rv << 1) | (x & 1); x >>= 1; }
    bitRev[i] = rv;
  }
  const ntt4096 = (arr, root, Q, isInv, invN) => {
    for (let i = 0; i < nOrb; i++) {
      const j = bitRev[i];
      if (i < j) { const tmp = arr[i]; arr[i] = arr[j]; arr[j] = tmp; }
    }
    for (let len = 2; len <= nOrb; len <<= 1) {
      const half = len >> 1;
      const wLen = powModNum(root, nOrb / len, Q);
      for (let i = 0; i < nOrb; i += len) {
        let w = 1;
        for (let j = 0; j < half; j++) {
          const u = arr[i + j];
          const v = (arr[i + j + half] * w) % Q;
          let a = u + v; if (a >= Q) a -= Q;
          let b = u - v; if (b < 0) b += Q;
          arr[i + j] = a; arr[i + j + half] = b;
          w = (w * wLen) % Q;
        }
      }
    }
    if (isInv) for (let i = 0; i < nOrb; i++) arr[i] = (arr[i] * invN) % Q;
  };

  const fwdVertex = (scalarBig, isRow, useBaseG) => {
    const tbl = useBaseG ? combG : combZ;
    const M = isRow ? Binv : Dmat;
    const halfP = (p - 1) >> 1;
    const c0 = new Int32Array(nOrb), c1 = new Int32Array(nOrb), c2 = new Int32Array(nOrb);
    for (let i = 0; i < nOrb; i++) {
      const e = (scalarBig * wPows[i]) % rBig;
      const x = combPow(tbl, e);
      const v0 = (M[0][0] * x[0] + M[0][1] * x[1] + M[0][2] * x[2]) % p;
      const v1 = (M[1][0] * x[0] + M[1][1] * x[1] + M[1][2] * x[2]) % p;
      const v2 = (M[2][0] * x[0] + M[2][1] * x[1] + M[2][2] * x[2]) % p;
      c0[i] = v0 > halfP ? v0 - p : v0;
      c1[i] = v1 > halfP ? v1 - p : v1;
      c2[i] = v2 > halfP ? v2 - p : v2;
    }
    const specs = [];
    for (let s = 0; s < 3; s++) {
      const { Q, zeta3, zeta3Inv, wN, etaTw, gammaW } = rnsInfo[s];
      const z1 = isRow ? zeta3 : zeta3Inv;
      const z2 = (z1 * z1) % Q;
      const chSpecs = [];
      for (let w = 0; w < 3; w++) {
        const zw1 = w === 0 ? 1 : (w === 1 ? z1 : z2);
        const zw2 = (zw1 * zw1) % Q;
        const arr = new Int32Array(nOrb);
        const gw = gammaW[w], tw = etaTw[w];
        for (let i = 0; i < nOrb; i++) {
          let val = (c0[i] + c1[i] * zw1 + c2[i] * zw2) % Q;
          if (val < 0) val += Q;
          if (isRow) {
            if (i === 0) arr[0] = (val * tw[0]) % Q;
            else arr[nOrb - i] = (((val * gw) % Q) * tw[nOrb - i]) % Q;
          } else {
            arr[i] = (val * tw[i]) % Q;
          }
        }
        ntt4096(arr, wN, Q, false, 0);
        chSpecs.push(arr);
      }
      specs.push(chSpecs);
    }
    return specs;
  };

  const evalEdge = (rowSpec, colSpec) => {
    const resP = [new Int32Array(d), new Int32Array(d), new Int32Array(d)];
    for (let s = 0; s < 3; s++) {
      const { Q, zeta3Inv, invWN, invN, inv3, invEtaTw } = rnsInfo[s];
      const Schan = [];
      for (let w = 0; w < 3; w++) {
        const a = rowSpec[s][w], b = colSpec[s][w], invTw = invEtaTw[w];
        const prod = new Int32Array(nOrb);
        for (let i = 0; i < nOrb; i++) prod[i] = (a[i] * b[i]) % Q;
        ntt4096(prod, invWN, Q, true, invN);
        for (let i = 0; i < nOrb; i++) prod[i] = (prod[i] * invTw[i]) % Q;
        Schan.push(prod);
      }
      const z1 = zeta3Inv, z2 = (z1 * z1) % Q;
      const out = resP[s];
      for (let j0 = 0; j0 < nOrb; j0++) {
        const s0 = Schan[0][j0], s1 = Schan[1][j0], s2 = Schan[2][j0];
        out[j0] = (((s0 + s1 + s2) % Q) * inv3) % Q;
        out[(j0 + cFrob * nOrb) % d] = (((s0 + s1 * z1 + s2 * z2) % Q) * inv3) % Q;
        out[(j0 + 2 * cFrob * nOrb) % d] = (((s0 + s1 * z2 + s2 * z1) % Q) * inv3) % Q;
      }
    }
    const outP = new Int32Array(d);
    for (let j = 0; j < d; j++) {
      let sumP = 0, sumQ412 = 0;
      for (let s = 0; s < 3; s++) {
        const { Q, MsModP, invMs } = rnsInfo[s];
        let ys = (resP[s][j] * invMs) % Q;
        if (ys > (Q - 1) / 2) ys -= Q;
        let yModP = ys % p; if (yModP < 0) yModP += p;
        sumP = (sumP + yModP * MsModP) % p;
        sumQ412 += Math.round((ys / Q) * 4096);
      }
      const kq = Math.round(sumQ412 / 4096);
      let v = (sumP - kq * QmodP) % p;
      if (v < 0) v += p;
      outP[j] = v;
    }
    return outP;
  };

  const canonGal = (x) => {
    const f1 = frob3(x), f2 = frob3(f1);
    const s0 = `${x[0]},${x[1]},${x[2]}`, s1 = `${f1[0]},${f1[1]},${f1[2]}`, s2 = `${f2[0]},${f2[1]},${f2[2]}`;
    return s0 < s1 ? (s0 < s2 ? s0 : s2) : (s1 < s2 ? s1 : s2);
  };
  const bsgsVerify = (al1, be1, j1, al2, be2, j2, knownSide2 = false) => {
    const m = 64;
    const wj1 = powMod(omegaBig, BigInt(j1), rBig);
    const wj2 = powMod(omegaBig, BigInt(j2), rBig);
    const baby = new Map();
    let ws = 1n;
    for (let s = 0; s < m; s++) {
      const u2s = knownSide2
        ? combPow(combG, (al2 * ws) % rBig)
        : mul3(combPow(combG, (al2 * ws) % rBig), combPow(combZ, ((be2 * wj2) % rBig) * ws % rBig));
      const key = canonGal(u2s);
      if (!baby.has(key)) baby.set(key, []);
      baby.get(key).push(s);
      ws = (ws * omegaBig) % rBig;
    }
    const giantStep = powMod(omegaBig, BigInt(d - m), rBig);
    let wtm = 1n;
    for (let t = 0; t < m; t++) {
      const u1t = mul3(combPow(combG, (al1 * wtm) % rBig), combPow(combZ, ((be1 * wj1) % rBig) * wtm % rBig));
      const key = canonGal(u1t);
      if (baby.has(key)) {
        for (const s of baby.get(key)) {
          const wS = powMod(omegaBig, BigInt(s), rBig);
          let cur = knownSide2
            ? combPow(combG, (al2 * wS) % rBig)
            : mul3(combPow(combG, (al2 * wS) % rBig), combPow(combZ, ((be2 * wj2) % rBig) * wS % rBig));
          let pPow = 1n;
          for (let t0 = 0; t0 < 3; t0++) {
            if (u1t[0] === cur[0] && u1t[1] === cur[1] && u1t[2] === cur[2]) {
              return (powMod(omegaBig, BigInt(t * m + s), rBig) * pPow) % rBig;
            }
            cur = frob3(cur); pPow = (pPow * pBig) % rBig;
          }
        }
      }
      wtm = (wtm * giantStep) % rBig;
    }
    return null;
  };

  // (1) Blind Zig-Zag Path P_inf recovery (only 1 live cached previous vertex)
  let seed = 0x123456789abcdef1n;
  const nextScalar = () => {
    seed = (seed * 6364136223846793005n + 1442695040888963407n) & ((1n << 64n) - 1n);
    return (seed % (rBig - 1n)) + 1n;
  };
  const seen = new Map();
  const rowSc = [], colSc = [];
  let prevSpec = null, zzRec = null, zzTiles = 0, zzBsgs = 0;
  for (let m = 0; m < 20 && zzRec === null; m++) {
    const u = Math.floor((m + 1) / 2), v = Math.floor(m / 2);
    let rSpec, cSpec;
    if (m === 0) {
      rowSc[0] = nextScalar(); colSc[0] = nextScalar();
      rSpec = fwdVertex(rowSc[0], true, true);
      cSpec = fwdVertex(colSc[0], false, false);
      prevSpec = cSpec;
    } else if (m % 2 === 1) {
      rowSc[u] = nextScalar();
      rSpec = fwdVertex(rowSc[u], true, true);
      cSpec = prevSpec;
      prevSpec = rSpec;
    } else {
      colSc[v] = nextScalar();
      rSpec = prevSpec;
      cSpec = fwdVertex(colSc[v], false, false);
      prevSpec = cSpec;
    }
    const vals = evalEdge(rSpec, cSpec);
    if (m === 0) {
      for (const jChk of [0, 17, 4097]) {
        const eChk = (rowSc[u] + ((colSc[v] * aSecret) % rBig) * powMod(omegaBig, BigInt(jChk), rBig)) % rBig;
        let sumTr = 0;
        for (let i = 0; i < nOrb; i++) {
          const x = combPow(combG, (eChk * wPows[i]) % rBig);
          sumTr = (sumTr + tr3(x)) % p;
        }
        assert.strictEqual(vals[jChk], sumTr, `42.23b evalEdge mismatch vs direct T_H oracle at j=${jChk}`);
      }
    }
    zzTiles++;
    for (let j = 0; j < d; j++) {
      const y = vals[j];
      const bucket = seen.get(y);
      if (bucket !== undefined) {
        for (const prev of bucket) {
          if (prev.u !== u || prev.v !== v || prev.j !== j) {
            zzBsgs++;
            const h = bsgsVerify(rowSc[u], colSc[v], j, rowSc[prev.u], colSc[prev.v], prev.j, false);
            if (h !== null) {
              const wj1 = powMod(omegaBig, BigInt(j), rBig);
              const wj2 = powMod(omegaBig, BigInt(prev.j), rBig);
              const num = mod(h * rowSc[prev.u] - rowSc[u], rBig);
              const den = mod(colSc[v] * wj1 - ((h * colSc[prev.v]) % rBig) * wj2, rBig);
              if (den !== 0n) {
                const aCand = (num * powMod(den, rBig - 2n, rBig)) % rBig;
                const chk = pow3Big(g, aCand);
                if (chk[0] === z[0] && chk[1] === z[1] && chk[2] === z[2]) { zzRec = aCand; break; }
              }
            }
          }
        }
        if (zzRec !== null) break;
        bucket.push({ u, v, j });
      } else {
        seen.set(y, [{ u, v, j }]);
      }
    }
  }
  assert.strictEqual(zzRec, aSecret, '42.23-bit blind Zig-Zag DLP recovery failed');
  const tZZ = Date.now() - tStart;

  // (2) Blind Freeze-and-Stream recovery (Theorem 4.3: 2 frozen known-base tiles + streaming target tiles)
  const tFS0 = Date.now();
  const frozenT0 = new Map();
  for (let t = 0; t < 2; t++) {
    const alK = nextScalar(), beK = nextScalar();
    const vals = evalEdge(fwdVertex(alK, true, true), fwdVertex(beK, false, true));
    for (let j = 0; j < d; j++) {
      const eKnown = (alK + beK * powMod(omegaBig, BigInt(j), rBig)) % rBig;
      const bkt = frozenT0.get(vals[j]);
      if (bkt !== undefined) bkt.push(eKnown);
      else frozenT0.set(vals[j], [eKnown]);
    }
  }
  let fsRec = null, fsStreamTiles = 0, fsBsgs = 0;
  for (let m = 0; m < 25 && fsRec === null; m++) {
    const alT = nextScalar(), beT = nextScalar();
    const vals = evalEdge(fwdVertex(alT, true, true), fwdVertex(beT, false, false));
    fsStreamTiles++;
    for (let j = 0; j < d; j++) {
      const bkt = frozenT0.get(vals[j]);
      if (bkt !== undefined) {
        for (const eKnown of bkt) {
          fsBsgs++;
          const h = bsgsVerify(alT, beT, j, eKnown, 0n, 0, true);
          if (h !== null) {
            const wj1 = powMod(omegaBig, BigInt(j), rBig);
            const aCand = (mod(h * eKnown - alT, rBig) * powMod(mod(beT * wj1, rBig), rBig - 2n, rBig)) % rBig;
            const chk = pow3Big(g, aCand);
            if (chk[0] === z[0] && chk[1] === z[1] && chk[2] === z[2]) { fsRec = aCand; break; }
          }
        }
        if (fsRec !== null) break;
      }
    }
  }
  assert.strictEqual(fsRec, aSecret, '42.23-bit blind Freeze-and-Stream DLP recovery failed');
  const tFS = Date.now() - tFS0;

  // (3) Batched K_{2,2} Freeze-and-Stream recovery (Theorem 4.3(2): 2+2 forward transforms -> 4 tiles tested against frozen T_0)
  const tBFS0 = Date.now();
  let bfsRec = null, bfsBlocks = 0, bfsBsgs = 0;
  for (let blk = 0; blk < 10 && bfsRec === null; blk++) {
    bfsBlocks++;
    const alB = [nextScalar(), nextScalar()];
    const beB = [nextScalar(), nextScalar()];
    const rSpecs = alB.map((al) => fwdVertex(al, true, true));
    const cSpecs = beB.map((be) => fwdVertex(be, false, false));
    for (let u = 0; u < 2 && bfsRec === null; u++) {
      for (let v = 0; v < 2 && bfsRec === null; v++) {
        const vals = evalEdge(rSpecs[u], cSpecs[v]);
        for (let j = 0; j < d; j++) {
          const bkt = frozenT0.get(vals[j]);
          if (bkt !== undefined) {
            for (const eKnown of bkt) {
              bfsBsgs++;
              const h = bsgsVerify(alB[u], beB[v], j, eKnown, 0n, 0, true);
              if (h !== null) {
                const wj1 = powMod(omegaBig, BigInt(j), rBig);
                const aCand = (mod(h * eKnown - alB[u], rBig) * powMod(mod(beB[v] * wj1, rBig), rBig - 2n, rBig)) % rBig;
                const chk = pow3Big(g, aCand);
                if (chk[0] === z[0] && chk[1] === z[1] && chk[2] === z[2]) { bfsRec = aCand; break; }
              }
            }
            if (bfsRec !== null) break;
          }
        }
      }
    }
  }
  assert.strictEqual(bfsRec, aSecret, '42.23-bit blind batched K_{2,2} Freeze-and-Stream DLP recovery failed');
  const tBFS = Date.now() - tBFS0;
  console.log(
    `PASSED Live Blind 42.23-bit Pairing DLP (r=5167799685121, k=3, d=12288, n=4096, 3-prime Q4.12 RNS + Radix-2 NTT + m'=64 BSGS):` +
    `\n    * Online Zig-Zag P_inf (1 rolling slot): recovered a=${zzRec} in ${zzTiles} tiles (${zzBsgs} BSGS checks) in ${tZZ} ms.` +
    `\n    * Freeze-and-Stream (2 frozen + ${fsStreamTiles} stream tiles): recovered a=${fsRec} (${fsBsgs} BSGS checks) in ${tFS} ms.` +
    `\n    * Batched K_{2,2} Freeze-and-Stream (2 frozen + ${bfsBlocks} block${bfsBlocks === 1 ? '' : 's'}): recovered a=${bfsRec} (${bfsBsgs} BSGS checks) in ${tBFS} ms.`
  );
}

// =========================================================================
// 2. LIVE BLIND 36.51-BIT k=12 BLS12 FULL-STACK PAIRING DLP BENCHMARK
// =========================================================================
function verifyLiveBlindBLS12() {
  const t0 = Date.now();
  const uSeed = 559n;
  const r = uSeed ** 4n - uSeed ** 2n + 1n; // 97,644,062,881 (36.51 bits)
  assert.strictEqual(((uSeed - 1n) ** 2n * r) % 3n, 0n, 'BLS12 u=559 p(u) numerator must be divisible by 3');
  const p = ((uSeed - 1n) ** 2n * r) / 3n + uSeed; // 10,134,281,998,293,787 (53.17 bits, p = 7 mod 12)
  assert(isPrime64(r) && isPrime64(p) && p % 12n === 7n);
  assert.strictEqual(powMod(p, 12n, r), 1n);
  assert(powMod(p, 6n, r) !== 1n && powMod(p, 4n, r) !== 1n);
  const kDeg = 12, n1a = 4, n1b = 5, n2 = 13, slotLen = n1b * n2, nOrb = n1a * slotLen, kn1 = kDeg * n1a * n1b, P = 32;
  const d = BigInt(kDeg * nOrb); // 3120
  assert.strictEqual((r - 1n) % d, 0n);

  // Sharpened <=14-mul O(k) Kummer sigma^2-eigenbasis tower context (Proposition 3.3)
  const xi = [4n, 1n];
  const K12 = buildKummer12(p, xi);
  const { mul12, frob12 } = K12;
  const one12 = [[1n, 0n], [0n, 0n], [0n, 0n], [0n, 0n], [0n, 0n], [0n, 0n]];
  const pow12 = (A, e) => { let res = one12, b = A; while (e > 0n) { if (e & 1n) res = mul12(res, b); b = mul12(b, b); e >>= 1n; } return res; };
  const invCyc12 = (A) => A.map((cj, j) => (j % 2 === 0 ? cj : [mod(-cj[0], p), mod(-cj[1], p)]));
  const eq12 = (A, B) => A.every((c, j) => c[0] === B[j][0] && c[1] === B[j][1]);

  const hardExp = (p ** 4n - p * p + 1n) / r;
  assert.strictEqual((p ** 4n - p * p + 1n) % r, 0n);
  const finalExp = (x) => {
    const x1 = pow12(x, p ** 6n - 1n);
    const x2 = mul12(pow12(x1, p * p), x1);
    return pow12(x2, hardExp);
  };
  let g = one12;
  for (let t = 2n; t < 20n; t++) {
    const cand = finalExp([[t, 1n], [1n, 0n], [0n, 1n], [0n, 0n], [0n, 0n], [0n, 0n]]);
    if (!eq12(cand, one12)) { g = cand; break; }
  }
  assert(!eq12(g, one12), 'Failed to find nontrivial generator g on u=559 BLS12');
  assert(eq12(pow12(g, r), one12));
  assert(eq12(mul12(g, invCyc12(g)), one12));

  const omega = findOrderRoot(d, r);
  let cFrob = 0;
  for (let c = 1; c < kDeg; c++) {
    if (powMod(omega, BigInt(c * nOrb), r) === p % r) { cFrob = c; break; }
  }
  assert(cFrob > 0, 'Failed to determine Frobenius exponent kappa');
  let cBar = 1;
  while ((cFrob * cBar) % kDeg !== 1) cBar++;

  const halfP = (p - 1n) >> 1n;
  const liftP = (v) => (v > halfP ? v - p : v);
  const toNormal12 = (X) => K12.fastTowerToNormal12Unscaled(X).vec.map(liftP);
  const toDual12 = (Z) => K12.fastTowerToDual12Scaled(Z, 'sparse').vec.map(liftP);

  // Centered signed-digit 10-bit fixed-base comb (W=4, b_top=7) using free inversion x^{-1} = sigma^6(x)
  const buildSignedComb = (base) => {
    const W = 4, b = 10, half = 1 << (b - 1), topHalf = 1 << 6;
    const tbls = [];
    for (let w = 0; w < W; w++) {
      const maxD = w === W - 1 ? topHalf : half;
      const step = pow12(base, 1n << BigInt(w * b));
      const tbl = [one12];
      for (let v = 1; v <= maxD; v++) tbl.push(mul12(tbl[v - 1], step));
      tbls.push(tbl);
    }
    return tbls;
  };
  const combSignedPow = (tbls, eIn) => {
    const e = mod(eIn, r);
    const neg = e > (r - 1n) / 2n;
    let cur = neg ? (r - e) : e;
    let res = one12;
    for (let w = 0; w < 4; w++) {
      let dig = Number(cur & 1023n);
      cur >>= 10n;
      if (w < 3 && dig > 512) { dig -= 1024; cur += 1n; }
      if (w === 3) assert(cur === 0n && dig <= 64, `Signed comb top-window overflow: dig=${dig}, rem=${cur}`);
      if (dig !== 0) {
        const pt = tbls[w][Math.abs(dig)];
        res = mul12(res, dig > 0 ? pt : invCyc12(pt));
      }
    }
    return neg ? invCyc12(res) : res;
  };

  const aSecret = 31415926535n;
  const z = pow12(g, aSecret);
  const combG = buildSignedComb(g);
  const combZ = buildSignedComb(z);
  for (const testExp of [0n, 1n, (r - 1n) / 2n, (r + 1n) / 2n, r - 1n, 91234567891n, (1n << 30n) - 1n]) {
    assert(eq12(combSignedPow(combG, testExp), pow12(g, testExp)), `Signed comb mismatch at e=${testExp}`);
  }

  // 3 genuine 42-bit CRT primes (= 1 mod lcm(12*20, 32, 4) = 480)
  const crtPrimes = [4398046506241n, 4398046505761n, 4398046504801n];
  const Qprod = crtPrimes.reduce((a, b) => a * b, 1n);
  assert(Qprod > d * (p - 1n) * (p - 1n));
  const QmodP = Qprod % p;
  const rnsInfo = crtPrimes.map((Q) => {
    assert(isPrime64(Q) && (Q - 1n) % 480n === 0n);
    const Ms = Qprod / Q;
    const invMs = powMod(Ms % Q, Q - 2n, Q);
    const psi = findOrderRoot(kn1, Q);
    const zeta12 = powMod(psi, BigInt(n1a * n1b), Q);
    const omegaA = powMod(psi, BigInt(kDeg * n1b), Q);
    const omegaB = powMod(psi, BigInt(kDeg * n1a), Q);
    const r4 = omegaA;
    const r32 = findOrderRoot(P, Q);
    const rader5 = makeCyclicRader5(Q, omegaB, r4);
    return {
      Q, MsModP: Ms % p, invMs, psi, zeta12, zeta12Inv: powMod(zeta12, BigInt(kDeg - 1), Q),
      omegaA, omegaAInv: powMod(omegaA, BigInt(n1a - 1), Q), omegaB, r32, r32Inv: powMod(r32, BigInt(P - 1), Q),
      inv4: powMod(BigInt(n1a), Q - 2n, Q), inv12: powMod(BigInt(kDeg), Q - 2n, Q),
      rader5,
    };
  });

  const ntt32 = makeRadix2NttBig(P);

  const wPows = [1n];
  for (let i = 1; i < nOrb; i++) wPows.push((wPows[i - 1] * omega) % r);

  const fwdVertex = (scalar, isRow, opt = {}) => {
    const wPowsUse = opt.wPows ?? wPows;
    const cBarUse = opt.cBar ?? cBar;
    const tbl = isRow ? combG : combZ;
    const coords = new Array(nOrb);
    for (let i = 0; i < nOrb; i++) {
      const pt = combSignedPow(tbl, (scalar * wPowsUse[i]) % r);
      coords[i] = isRow ? toNormal12(pt) : toDual12(pt);
    }
    const perPrime = [];
    for (let s = 0; s < 3; s++) {
      const info = rnsInfo[s];
      const { Q, psi, zeta12, zeta12Inv, omegaA } = info;
      const zBase = isRow ? zeta12 : zeta12Inv;
      const chSlots = [];
      for (let w = 0; w < kDeg; w++) {
        const zw = powMod(zBase, BigInt(w), Q);
        const zPows = [1n];
        for (let u = 1; u < kDeg; u++) zPows.push((zPows[u - 1] * zw) % Q);
        const gammaW = powMod(zeta12, BigInt(posMod(-w * cBarUse, 12)), Q);
        const poly = new Array(nOrb).fill(0n);
        for (let i = 0; i < nOrb; i++) {
          let sum = 0n;
          const ci = coords[i];
          for (let u = 0; u < kDeg; u++) sum = (sum + mod(ci[u], Q) * zPows[u]) % Q;
          if (isRow) {
            if (i === 0) poly[0] = sum;
            else poly[nOrb - i] = (sum * gammaW) % Q;
          } else {
            poly[i] = sum;
          }
        }
        const etaA = powMod(psi, BigInt(posMod(w * cBarUse * n1b, kn1)), Q);
        const slots = Array.from({ length: n1a }, () => new Array(slotLen).fill(0n));
        for (let ma = 0; ma < n1a; ma++) {
          const rootA = (etaA * powMod(omegaA, BigInt(ma), Q)) % Q;
          const rPows = [1n];
          for (let ia = 1; ia < n1a; ia++) rPows.push((rPows[ia - 1] * rootA) % Q);
          for (let l = 0; l < slotLen; l++) {
            let acc = 0n;
            for (let ia = 0; ia < n1a; ia++) acc = (acc + poly[ia * slotLen + l] * rPows[ia]) % Q;
            slots[ma][l] = acc;
          }
        }
        chSlots.push(slots);
      }
      perPrime.push(chSlots);
    }
    return perPrime;
  };

  const evalEdge = (rowSpec, colSpec, opt = {}) => {
    const cFrobUse = opt.cFrob ?? cFrob;
    const cBarUse = opt.cBar ?? cBar;
    const resP = [new Array(Number(d)), new Array(Number(d)), new Array(Number(d))];
    for (let s = 0; s < 3; s++) {
      const info = rnsInfo[s];
      const { Q, psi, zeta12Inv, omegaAInv, omegaB, r32, r32Inv, inv4, inv12 } = info;
      const Schan = Array.from({ length: kDeg }, () => new Array(nOrb).fill(0n));
      for (let w = 0; w < kDeg; w++) {
        const etaA = powMod(psi, BigInt(posMod(w * cBarUse * n1b, kn1)), Q);
        const invEtaAPows = [1n];
        const invEtaA = powMod(etaA, Q - 2n, Q);
        for (let ia = 1; ia < n1a; ia++) invEtaAPows.push((invEtaAPows[ia - 1] * invEtaA) % Q);
        const slotsC = [];
        for (let ma = 0; ma < n1a; ma++) {
          const slA = rowSpec[s][w][ma], slB = colSpec[s][w][ma];
          const etaB = powMod(psi, BigInt(posMod(w * cBarUse + kDeg * ma, kn1)), Q);
          const invEtaB = powMod(etaB, Q - 2n, Q);
          const twB = [1n], invTwB = [1n];
          for (let ib = 1; ib < n1b; ib++) { twB.push((twB[ib - 1] * etaB) % Q); invTwB.push((invTwB[ib - 1] * invEtaB) % Q); }
          const subA = Array.from({ length: n1b }, () => new Array(n2).fill(0n));
          const subB = Array.from({ length: n1b }, () => new Array(n2).fill(0n));
          for (let j = 0; j < n2; j++) {
            const cA = info.rader5(Array.from({ length: n1b }, (_, ib) => (slA[ib * n2 + j] * twB[ib]) % Q), false);
            const cB = info.rader5(Array.from({ length: n1b }, (_, ib) => (slB[ib * n2 + j] * twB[ib]) % Q), false);
            for (let mb = 0; mb < n1b; mb++) { subA[mb][j] = cA[mb]; subB[mb][j] = cB[mb]; }
          }
          const subC = Array.from({ length: n1b }, () => new Array(n2).fill(0n));
          for (let mb = 0; mb < n1b; mb++) {
            const rootB = (etaB * powMod(omegaB, BigInt(mb), Q)) % Q;
            const padA = subA[mb].concat(new Array(P - n2).fill(0n));
            const padB = subB[mb].concat(new Array(P - n2).fill(0n));
            const fA = ntt32(padA, Q, r32, false), fB = ntt32(padB, Q, r32, false);
            const lin = ntt32(fA.map((v, i) => (v * fB[i]) % Q), Q, r32Inv, true);
            for (let idx = 0; idx < 2 * n2 - 1; idx++) {
              if (idx < n2) subC[mb][idx] = (subC[mb][idx] + lin[idx]) % Q;
              else subC[mb][idx - n2] = (subC[mb][idx - n2] + lin[idx] * rootB) % Q;
            }
          }
          const slC = new Array(slotLen).fill(0n);
          for (let j = 0; j < n2; j++) {
            const colOut = info.rader5(Array.from({ length: n1b }, (_, mb) => subC[mb][j]), true);
            for (let ib = 0; ib < n1b; ib++) slC[ib * n2 + j] = (colOut[ib] * invTwB[ib]) % Q;
          }
          slotsC.push(slC);
        }
        for (let l = 0; l < slotLen; l++) {
          for (let ia = 0; ia < n1a; ia++) {
            let sum = 0n;
            const wk = powMod(omegaAInv, BigInt(ia), Q);
            let wp = 1n;
            for (let ma = 0; ma < n1a; ma++) { sum = (sum + slotsC[ma][l] * wp) % Q; wp = (wp * wk) % Q; }
            Schan[w][ia * slotLen + l] = (((sum * inv4) % Q) * invEtaAPows[ia]) % Q;
          }
        }
      }
      for (let r0 = 0; r0 < kDeg; r0++) {
        const zr = powMod(zeta12Inv, BigInt(r0), Q);
        const zP = [1n];
        for (let w = 1; w < kDeg; w++) zP.push((zP[w - 1] * zr) % Q);
        for (let j0 = 0; j0 < nOrb; j0++) {
          let sum = 0n;
          for (let w = 0; w < kDeg; w++) sum = (sum + Schan[w][j0] * zP[w]) % Q;
          resP[s][(j0 + r0 * cFrobUse * nOrb) % Number(d)] = (sum * inv12) % Q;
        }
      }
    }
    const outP = new Array(Number(d));
    for (let j = 0; j < Number(d); j++) {
      let sumP = 0n, sumQ412 = 0;
      for (let s = 0; s < 3; s++) {
        const { Q, MsModP, invMs } = rnsInfo[s];
        let ys = (resP[s][j] * invMs) % Q;
        if (ys > (Q - 1n) / 2n) ys -= Q;
        sumP = mod(sumP + mod(ys, p) * MsModP, p);
        sumQ412 += Math.round((Number(ys) / Number(Q)) * 4096);
      }
      const kq = BigInt(Math.round(sumQ412 / 4096));
      outP[j] = mod(sumP - mod(kq, p) * QmodP, p);
    }
    return outP;
  };

  const bsgs12 = (al1, be1, j1, al2, be2, j2) => {
    const m = 17;
    const wj1 = powMod(omega, BigInt(j1), r), wj2 = powMod(omega, BigInt(j2), r);
    const baby = new Map();
    let ws = 1n;
    for (let s = 0; s < m; s++) {
      const u2s = mul12(combSignedPow(combG, (al2 * ws) % r), combSignedPow(combZ, ((be2 * wj2) % r) * ws % r));
      const key = u2s[0][0];
      if (!baby.has(key)) baby.set(key, []);
      baby.get(key).push(s);
      ws = (ws * omega) % r;
    }
    const giantStep = powMod(omega, d - BigInt(m), r);
    let wtm = 1n;
    for (let t = 0; t < m; t++) {
      const u1t = mul12(combSignedPow(combG, (al1 * wtm) % r), combSignedPow(combZ, ((be1 * wj1) % r) * wtm % r));
      const key = u1t[0][0];
      if (baby.has(key)) {
        for (const s of baby.get(key)) {
          const wS = powMod(omega, BigInt(s), r);
          let cur = mul12(combSignedPow(combG, (al2 * wS) % r), combSignedPow(combZ, ((be2 * wj2) % r) * wS % r));
          let pPow = 1n;
          for (let t0 = 0; t0 < kDeg; t0++) {
            if (eq12(u1t, cur)) return (powMod(omega, BigInt(t * m + s), r) * pPow) % r;
            cur = frob12(cur); pPow = (pPow * p) % r;
          }
        }
      }
      wtm = (wtm * giantStep) % r;
    }
    return null;
  };

  let seed = 0xfeedfacecafebeefn;
  const nextSc = () => {
    seed = (seed * 6364136223846793005n + 1442695040888963407n) & ((1n << 64n) - 1n);
    return (seed % (r - 1n)) + 1n;
  };
  const seen = new Map();
  const rowSc = [], colSc = [];
  let prevSpec = null, recA = null, tiles = 0, bsgsCnt = 0;
  for (let m = 0; m < 16 && recA === null; m++) {
    const u = Math.floor((m + 1) / 2), v = Math.floor(m / 2);
    let rSpec, cSpec;
    if (m === 0) {
      rowSc[0] = nextSc(); colSc[0] = nextSc();
      rSpec = fwdVertex(rowSc[0], true); cSpec = fwdVertex(colSc[0], false);
      prevSpec = cSpec;
    } else if (m % 2 === 1) {
      rowSc[u] = nextSc();
      rSpec = fwdVertex(rowSc[u], true); cSpec = prevSpec; prevSpec = rSpec;
    } else {
      colSc[v] = nextSc();
      rSpec = prevSpec; cSpec = fwdVertex(colSc[v], false); prevSpec = cSpec;
    }
    const vals = evalEdge(rSpec, cSpec);
    if (m === 0) {
      for (const jChk of [0, 19, 1561]) {
        const eChk = (rowSc[u] + ((colSc[v] * aSecret) % r) * powMod(omega, BigInt(jChk), r)) % r;
        let sumC00 = 0n;
        let wCur = 1n;
        for (let i = 0; i < nOrb; i++) {
          const x = combSignedPow(combG, (eChk * wCur) % r);
          sumC00 = (sumC00 + x[0][0]) % p;
          wCur = (wCur * omega) % r;
        }
        assert.strictEqual(vals[jChk], (12n * sumC00) % p, `36.51b BLS12 evalEdge mismatch vs direct T_H oracle at j=${jChk}`);
      }
    }
    tiles++;
    for (let j = 0; j < Number(d); j++) {
      const y = vals[j];
      const bucket = seen.get(y);
      if (bucket !== undefined) {
        for (const prev of bucket) {
          if (prev.u !== u || prev.v !== v || prev.j !== j) {
            bsgsCnt++;
            const h = bsgs12(rowSc[u], colSc[v], j, rowSc[prev.u], colSc[prev.v], prev.j);
            if (h !== null) {
              const wj1 = powMod(omega, BigInt(j), r), wj2 = powMod(omega, BigInt(prev.j), r);
              const num = mod(h * rowSc[prev.u] - rowSc[u], r);
              const den = mod(colSc[v] * wj1 - ((h * colSc[prev.v]) % r) * wj2, r);
              if (den !== 0n) {
                const aCand = (num * powMod(den, r - 2n, r)) % r;
                if (eq12(pow12(g, aCand), z)) { recA = aCand; break; }
              }
            }
          }
        }
        if (recA !== null) break;
        bucket.push({ u, v, j });
      } else {
        seen.set(y, [{ u, v, j }]);
      }
    }
  }
  assert.strictEqual(recA, aSecret, '36.51-bit blind k=12 BLS12 full-stack DLP recovery failed');

  // Verify nontrivial Frobenius exponent kappa = 11 (mod 12) directly through fwdVertex + evalEdge
  {
    const omega11 = powMod(omega, 11n, r);
    const cFrob11 = 11, cBar11 = 11;
    assert.strictEqual(powMod(omega11, BigInt(cFrob11 * nOrb), r), p % r, 'Expected kappa = 11 mod 12');
    const alK = 1234567n, beK = 7654321n;
    const w11Pows = [1n];
    for (let i = 1; i < nOrb; i++) w11Pows.push((w11Pows[i - 1] * omega11) % r);
    const opt11 = { wPows: w11Pows, cFrob: cFrob11, cBar: cBar11 };
    const out11 = evalEdge(fwdVertex(alK, true, opt11), fwdVertex(beK, false, opt11), opt11);
    const trace12 = (x) => mod(12n * x[0][0], p);
    for (let r0 = 0; r0 < 12; r0++) {
      const jChk = (r0 * 17 + r0 * cFrob11 * nOrb) % Number(d);
      const eJ = mod(alK + beK * aSecret * powMod(omega11, BigInt(jChk), r), r);
      let oracle = 0n;
      for (let i = 0; i < nOrb; i++) oracle = (oracle + trace12(combSignedPow(combG, (eJ * w11Pows[i]) % r))) % p;
      assert.strictEqual(out11[jChk], oracle, `Nontrivial k=12 kappa=11 mismatch at r0=${r0}, j=${jChk}`);
    }
  }
  console.log(
    `PASSED Live Blind 36.51-bit k=12 BLS12 Full-Stack DLP (u=559, r=97644062881, p=53.17b, d=3120=12*4*5*13):` +
    `\n    * Sharpened Kummer + Signed Free-Inv Comb + 3-Level Rader-4/P=32 + 3-Prime Q4.12 + 1-Slot Zig-Zag + 0-Mul Trace BSGS (m'=17):` +
    `\n      blindly recovered a=${recA} in ${tiles} tiles (${bsgsCnt} BSGS check${bsgsCnt === 1 ? '' : 's'}) in ${Date.now() - t0} ms.`
  );
}

module.exports = {
  verifyMediumScaleBlindDLP,
  verifyLiveBlindBLS12,
};
