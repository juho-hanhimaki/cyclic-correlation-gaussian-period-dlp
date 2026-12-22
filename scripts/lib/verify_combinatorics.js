'use strict';

/**
 * 3-level Rader splitting, pure non-smooth prime-n NTT folding, Remark 3.4 partial-Frobenius
 * invariance, nontrivial kappa != kappa_bar, K_{1,1} multiplicity, character-moment hierarchy,
 * zero-sentinel norm, odd-d complex Parseval, and unsigned 128-bit lazy spectral GEMM verifications:
 *   - Theorem 3.2:     3-level split n = 2*5*3 (cyclic Rader-4 + P=8), padded 3-smooth Rader-12/24,
 *                      pure non-smooth prime-n linear NTT folding (n1=1, n=13, P=32), and k=9 kappa!=kappa_bar
 *   - Remark 3.4:      Partial-Frobenius k_0 = gcd(k, d) < k invariance (T_H in F_{p^f} \ F_p, max rho <= rho_0)
 *   - Theorem 3.5(1):  Exact K_{1,1} coset multiplicity audit (odd d=15, even d=20, 6|d=36)
 *   - Proposition 3.6: Character-moment hierarchy M_2 = T_3(H,1)-d, M_4 = N_4(H) >= M_2^2 & K_{1,1} coverage
 *   - Theorem 4.2:     Zero-sentinel norm sum |eta_c - d|^2 = r*(d+1), odd-d complex Prop 2.3/Thm 4.2,
 *                      and 4x32x4 unsigned 128-bit lazy spectral GEMM
 *   - Section 5:       Thm 5.1 DFT frequency-block minor nonsingularity, Thm 5.2 Berlekamp-Massey minimal
 *                      recurrence degrees, Thm 5.3 F_p-cyclic code g_{c_1}(X) in F_p[X], and Prop 5.7 Cartan shells
 */

const assert = require('assert');
const {
  mod,
  posMod,
  powMod,
  isPrime64,
  makeFp2,
  makeFp3Cubic,
  findPrimitiveRoot,
  findOrderRoot,
  makeRadix2NttBig,
  buildFp3NormalContext,
  makeCyclicRader5,
} = require('./math');
const { APPENDIX_A_SETS } = require('./curves_data');

function verify3LevelRaderSplit() {
  const Q3 = 1801n; // 1800 = 8 * 9 * 25 => divisible by lcm(k*n1=30, P=8, raderLen=4) = 120
  assert(isPrime64(Q3) && (Q3 - 1n) % 120n === 0n);
  const n1a = 2, n1b = 5, n2 = 3, nTot = n1a * n1b * n2;
  const psi30 = findOrderRoot(30, Q3);
  const zeta3 = powMod(psi30, 10n, Q3); // exact order k = 3
  const gammaInv = zeta3;               // Y^30 - zeta3
  const etaA = powMod(psi30, 5n, Q3);   // etaA^2 = zeta3 (n1b = 5)
  const omegaA = powMod(psi30, 15n, Q3);// order n1a = 2 (-1)
  assert.strictEqual(powMod(etaA, 2n, Q3), gammaInv);
  assert.strictEqual(omegaA, Q3 - 1n);
  const omegaB = powMod(psi30, 6n, Q3); // order n1b = 5
  assert.strictEqual(powMod(omegaB, 5n, Q3), 1n);
  assert.notStrictEqual(omegaB, 1n);

  const r4 = findOrderRoot(4, Q3);
  const rader5 = makeCyclicRader5(Q3, omegaB, r4);
  const r8 = findOrderRoot(8, Q3);
  const inv8 = powMod(8n, Q3 - 2n, Q3);
  const ntt8 = (v, isInv) => {
    const rt = isInv ? powMod(r8, 7n, Q3) : r8;
    const out = new Array(8).fill(0n);
    for (let k = 0; k < 8; k++) {
      let s = 0n;
      for (let j = 0; j < 8; j++) s = (s + v[j] * powMod(rt, BigInt((k * j) % 8), Q3)) % Q3;
      out[k] = isInv ? (s * inv8) % Q3 : s;
    }
    return out;
  };

  const Ap = Array.from({ length: nTot }, (_, i) => BigInt((37 * i + 11) % 1000));
  const Bp = Array.from({ length: nTot }, (_, i) => BigInt((53 * i + 29) % 1000));
  const refProd = new Array(nTot).fill(0n);
  for (let i = 0; i < nTot; i++) {
    for (let j = 0; j < nTot; j++) {
      const idx = i + j, prod = (Ap[i] * Bp[j]) % Q3;
      if (idx < nTot) refProd[idx] = (refProd[idx] + prod) % Q3;
      else refProd[idx - nTot] = (refProd[idx - nTot] + prod * gammaInv) % Q3;
    }
  }

  const slotsC = [];
  for (let ma = 0; ma < n1a; ma++) {
    const rootA = (etaA * powMod(omegaA, BigInt(ma), Q3)) % Q3;
    const sliceA = new Array(n1b * n2).fill(0n);
    const sliceB = new Array(n1b * n2).fill(0n);
    for (let t = 0; t < n1b * n2; t++) {
      sliceA[t] = (Ap[t] + Ap[n1b * n2 + t] * rootA) % Q3;
      sliceB[t] = (Bp[t] + Bp[n1b * n2 + t] * rootA) % Q3;
    }
    const etaB = powMod(psi30, BigInt(1 + 3 * ma), Q3);
    assert.strictEqual(powMod(etaB, 5n, Q3), rootA);
    const subA = Array.from({ length: n1b }, () => new Array(n2).fill(0n));
    const subB = Array.from({ length: n1b }, () => new Array(n2).fill(0n));
    for (let j = 0; j < n2; j++) {
      const colA = [], colB = [];
      for (let ib = 0; ib < n1b; ib++) {
        const tw = powMod(etaB, BigInt(ib), Q3);
        colA.push((sliceA[ib * n2 + j] * tw) % Q3);
        colB.push((sliceB[ib * n2 + j] * tw) % Q3);
      }
      const fA = rader5(colA, false), fB = rader5(colB, false);
      for (let mb = 0; mb < n1b; mb++) { subA[mb][j] = fA[mb]; subB[mb][j] = fB[mb]; }
    }
    const subC = Array.from({ length: n1b }, () => new Array(n2).fill(0n));
    for (let mb = 0; mb < n1b; mb++) {
      const rootB = (etaB * powMod(omegaB, BigInt(mb), Q3)) % Q3;
      const padA = [...subA[mb], 0n, 0n, 0n, 0n, 0n];
      const padB = [...subB[mb], 0n, 0n, 0n, 0n, 0n];
      const fA8 = ntt8(padA, false), fB8 = ntt8(padB, false);
      const lin = ntt8(fA8.map((v, i) => (v * fB8[i]) % Q3), true);
      for (let idx = 0; idx < 2 * n2 - 1; idx++) {
        if (idx < n2) subC[mb][idx] = (subC[mb][idx] + lin[idx]) % Q3;
        else subC[mb][idx - n2] = (subC[mb][idx - n2] + lin[idx] * rootB) % Q3;
      }
    }
    const sliceC = new Array(n1b * n2).fill(0n);
    for (let j = 0; j < n2; j++) {
      const colIn = Array.from({ length: n1b }, (_, mb) => subC[mb][j]);
      const colOut = rader5(colIn, true);
      for (let ib = 0; ib < n1b; ib++) {
        const invTw = powMod(powMod(etaB, BigInt(ib), Q3), Q3 - 2n, Q3);
        sliceC[ib * n2 + j] = (colOut[ib] * invTw) % Q3;
      }
    }
    slotsC.push(sliceC);
  }
  const gotProd = new Array(nTot).fill(0n);
  const inv2Q = powMod(2n, Q3 - 2n, Q3);
  const invEtaA = powMod(etaA, Q3 - 2n, Q3);
  for (let t = 0; t < n1b * n2; t++) {
    gotProd[t] = ((slotsC[0][t] + slotsC[1][t]) * inv2Q) % Q3;
    gotProd[n1b * n2 + t] = (mod(slotsC[0][t] - slotsC[1][t], Q3) * inv2Q % Q3) * invEtaA % Q3;
  }
  assert.deepStrictEqual(gotProd, refProd);
  console.log('PASSED Thm 3.2 [3-Level Split + Rader-4 + P=8 NTT]: Exact product in F_1801[Y]/(Y^30 - zeta_3) via n1a=2, n1b=5 (Rader-4), n2=3 (P=8) (0/30 errors).');
}

function verifyK11MultiplicityAudit() {
  const rBig = 100000081n; // r - 1 = 2^4 * 3^2 * 5 * 138889
  assert(isPrime64(rBig) && isPrime64(138889n), 'rBig and 138889 must be prime');
  const gr = findPrimitiveRoot(rBig);
  const auditK11 = (dVal) => {
    const w = powMod(gr, (rBig - 1n) / dVal, rBig);
    const H = Array.from({ length: Number(dVal) }, (_, i) => powMod(w, BigInt(i), rBig));
    const counts = new Map();
    for (let i = 1; i < H.length; i++) {
      for (let j = 1; j < H.length; j++) {
        if (i === j) continue;
        const val = mod((H[i] - 1n) * powMod(mod(H[j] - H[i], rBig), rBig - 2n, rBig), rBig);
        const cid = powMod(val, dVal, rBig);
        counts.set(cid, (counts.get(cid) || 0) + 1);
      }
    }
    const hist = new Map();
    for (const c of counts.values()) hist.set(c, (hist.get(c) || 0) + 1);
    return hist;
  };
  const h15 = auditK11(15n);
  assert.strictEqual(h15.get(2), 84);
  assert.strictEqual(h15.get(14), 1);
  assert.strictEqual(h15.size, 2);
  const h20 = auditK11(20n);
  assert.strictEqual(h20.get(2), 18);
  assert.strictEqual(h20.get(4), 72);
  assert.strictEqual(h20.get(18), 1);
  assert.strictEqual(h20.size, 3);
  const h36 = auditK11(36n);
  assert.strictEqual(h36.get(2), 32);
  assert.strictEqual(h36.get(4), 218);
  assert.strictEqual(h36.get(6), 2);
  assert.strictEqual(h36.get(8), 26);
  assert.strictEqual(h36.get(34), 1);
  assert.strictEqual(h36.size, 5);
  console.log('PASSED Thm 3.5(1) [K_{1,1} Multiplicity Audit]: Odd d=15 (100% non-trivial mult-2 + trivial mult-14), even d=20 (mult-4 + 18 fixed pts), 6|d=36 (O(d) zeta_6 coincidences).');
}

function verifyZeroSentinelNorm() {
  const r = 61, p = 13, d = 6, NC = 10;
  const H = [1, 48, 47, 60, 13, 14];
  const Q = [];
  let q = 1;
  for (let i = 0; i < NC; i++) { Q.push(q); q = (q * 2) % r; }
  const eta = (c) => H.reduce((acc, h) => acc + Math.cos((2 * Math.PI * ((c * h) % r)) / r), 0);
  const sumSq = Q.reduce((acc, c) => acc + (eta(c) - d) ** 2, 0);
  assert(Math.abs(sumSq - r * (d + 1)) < 1e-9);
  const rhoZero = Math.log2((r * d * (d + 1)) / (r - 1)) / (2 * Math.log2(p));
  const rho0 = Math.log2((2 * r * d) / (r - 1)) / (2 * Math.log2(p));
  assert(rhoZero > rho0 && rhoZero < 2 * rho0);
  console.log(`PASSED Thm 4.2 [Zero-Sentinel Norm]: sum |eta_c - d|^2 = r*(d+1) = ${r * (d + 1)} exact; rho_zero=${rhoZero.toFixed(3)} (< 2*rho_0).`);
}

function verifyCharacterMomentHierarchy() {
  for (const [rM, dM] of [[61, 6], [61, 10], [127, 6], [127, 9]]) {
    const NC = (rM - 1) / dM;
    const gR = Number(findPrimitiveRoot(BigInt(rM)));
    const wM = Number(powMod(BigInt(gR), BigInt(NC), BigInt(rM)));
    const Hset = new Set();
    let cur = 1;
    for (let i = 0; i < dM; i++) { Hset.add(cur); cur = (cur * wM) % rM; }
    const dlog = new Int32Array(rM).fill(-1);
    cur = 1;
    for (let e = 0; e < rM - 1; e++) { dlog[cur] = e; cur = (cur * gR) % rM; }

    let T3 = 0;
    for (const u of Hset) for (const h of Hset) {
      if (Hset.has((u + h - 1 + rM) % rM)) T3++;
    }
    const A = [...Hset].filter((x) => x !== 1).map((x) => (x - 1 + rM) % rM);
    const cosetCounts = new Map();
    for (const a1 of A) for (const a2 of A) {
      const c = (dlog[a1] - dlog[a2] + rM - 1) % NC;
      cosetCounts.set(c, (cosetCounts.get(c) || 0) + 1);
    }
    let N4 = 0;
    for (const cnt of cosetCounts.values()) N4 += cnt * cnt;

    const k11Cosets = new Set();
    const Harr = [...Hset].filter((x) => x !== 1);
    for (const u of Harr) for (const v of Harr) {
      if (u === v) continue;
      const val = Number(mod(BigInt(u - 1) * powMod(mod(BigInt(v - u), BigInt(rM)), BigInt(rM - 2), BigInt(rM)), BigInt(rM)));
      k11Cosets.add(dlog[val] % NC);
    }

    let M2 = 0, M4 = 0;
    for (let m = 0; m < NC; m++) {
      let re = 0, im = 0;
      for (const a of A) {
        const ang = (2 * Math.PI * m * (dlog[a] % NC)) / NC;
        re += Math.cos(ang);
        im += Math.sin(ang);
      }
      const mag2 = re * re + im * im;
      M2 += mag2;
      M4 += mag2 * mag2;
    }
    M2 /= NC;
    M4 /= NC;
    assert(Math.abs(M2 - (T3 - dM)) < 1e-8, `M2 mismatch on (${rM},${dM}): ${M2} vs ${T3 - dM}`);
    assert(Math.abs(M4 - N4) < 1e-6, `M4 mismatch on (${rM},${dM}): ${M4} vs ${N4}`);
    assert(N4 >= (T3 - dM) * (T3 - dM), `Cauchy-Schwarz hierarchy violated on (${rM},${dM})`);
    assert(k11Cosets.size >= ((dM - 1) * (dM - 2)) ** 2 / N4 - 1e-9, `K11 coverage bound violated on (${rM},${dM})`);
  }
  console.log('PASSED Prop 3.6 [Character-Moment Hierarchy]: M_2 = T_3(H,1)-d, M_4 = N_4(H) >= (T_3(H,1)-d)^2 & K_{1,1} coverage exact on 4 groups.');
}

function verifyPaddedSmoothRader() {
  const verifyPaddedRader = (pRad, Lpad, qNtt) => {
    assert.strictEqual((qNtt - 1n) % BigInt(pRad), 0n);
    assert.strictEqual((qNtt - 1n) % BigInt(Lpad), 0n);
    let gRad = 2;
    while (true) {
      const seen = new Set();
      let cur = 1;
      for (let i = 0; i < pRad - 1; i++) { seen.add(cur); cur = (cur * gRad) % pRad; }
      if (seen.size === pRad - 1) break;
      gRad++;
    }
    const wP = findOrderRoot(pRad, qNtt);
    const wL = findOrderRoot(Lpad, qNtt);
    const wLinv = powMod(wL, qNtt - 2n, qNtt);
    const invL = powMod(BigInt(Lpad), qNtt - 2n, qNtt);
    const dftL = (arr, inv) => {
      const w = inv ? wLinv : wL;
      const out = new Array(Lpad).fill(0n);
      for (let k = 0; k < Lpad; k++) {
        let s = 0n;
        for (let j = 0; j < Lpad; j++) s = (s + arr[j] * powMod(w, BigInt((j * k) % Lpad), qNtt)) % qNtt;
        out[k] = inv ? (s * invL) % qNtt : s;
      }
      return out;
    };
    const m = pRad - 1;
    const gPows = [1];
    for (let i = 1; i < m; i++) gPows.push((gPows[i - 1] * gRad) % pRad);
    const gInvPows = [1];
    const gInv = Number(powMod(BigInt(gRad), BigInt(pRad - 2), BigInt(pRad)));
    for (let i = 1; i < m; i++) gInvPows.push((gInvPows[i - 1] * gInv) % pRad);
    const x = Array.from({ length: pRad }, (_, i) => BigInt((i * 137 + 29) % Number(qNtt)));
    const aPad = new Array(Lpad).fill(0n);
    const bPad = new Array(Lpad).fill(0n);
    for (let j = 0; j < m; j++) aPad[j] = x[gPows[j]];
    for (let j = 0; j < m; j++) {
      const val = powMod(wP, BigInt(gInvPows[j]), qNtt);
      bPad[j] = val;
      if (j > 0) bPad[Lpad - m + j] = val;
    }
    const A = dftL(aPad, false);
    const B = dftL(bPad, false);
    const C = dftL(A.map((v, i) => (v * B[i]) % qNtt), true);
    const yRader = new Array(pRad).fill(0n);
    yRader[0] = x.reduce((acc, v) => (acc + v) % qNtt, 0n);
    for (let k = 0; k < m; k++) yRader[gInvPows[k]] = (x[0] + C[k]) % qNtt;
    for (let k = 0; k < pRad; k++) {
      let naive = 0n;
      for (let j = 0; j < pRad; j++) naive = (naive + x[j] * powMod(wP, BigInt((j * k) % pRad), qNtt)) % qNtt;
      assert.strictEqual(yRader[k], naive, `Padded Rader-${Lpad} (p=${pRad}) mismatch at k=${k}`);
    }
  };
  assert(isPrime64(421n) && isPrime64(1321n));
  verifyPaddedRader(7, 12, 421n);
  verifyPaddedRader(11, 24, 1321n);
  console.log('PASSED Thm 3.2 [Padded 3-Smooth Rader]: p=7 (Rader-12, q=421) & p=11 (Rader-24, q=1321) matched exact DFT (0 errors).');
}

function verifyLazySpectralGemm() {
  const R = 4, L = 32; // 2 full 16-term lazy blocks testing maximum carryover (q-1) + 16*(q-1)^2 < 2^128
  const cp3Set = APPENDIX_A_SETS.find((s) => s.curveId === 'cp3-240' && s.isHBM);
  assert(cp3Set && cp3Set.primes.length > 0, 'Missing CP3-240 Appendix A prime set');
  const q62 = cp3Set.primes[0]; // < 2^62 (exact Appendix A prime)
  assert(isPrime64(q62), 'q62 must be prime');
  const max128 = (1n << 128n) - 1n;
  const A = Array.from({ length: R }, (_, u) => Array.from({ length: L }, (__, l) => (u === 0 ? (q62 - 1n) : (q62 - 1n) - BigInt(u * 31 + l * 7))));
  const Z = Array.from({ length: L }, (_, l) => Array.from({ length: R }, (__, v) => (v === 0 ? (q62 - 1n) : (q62 - 1n) - BigInt(l * 19 + v * 13))));
  for (let u = 0; u < R; u++) {
    for (let v = 0; v < R; v++) {
      let exact = 0n;
      let lazy = 0n;
      let chunk = 0;
      for (let l = 0; l < L; l++) {
        exact = (exact + A[u][l] * Z[l][v]) % q62;
        lazy += A[u][l] * Z[l][v];
        assert(lazy <= max128, 'unsigned 128-bit lazy spectral GEMM overflowed 2^128');
        chunk++;
        if (chunk === 16 || l === L - 1) { lazy %= q62; chunk = 0; }
      }
      assert.strictEqual(lazy, exact, `Lazy GEMM mismatch at (${u},${v})`);
    }
  }
  console.log('PASSED Thm 4.2 [128-Bit Lazy Spectral GEMM]: 4x32x4 bin accumulation (two full 16-term lazy blocks + max carryover, q<2^62) zero overflow & exact.');
}

function verifyKappaNeqKappaBar() {
  // Theorem 3.2 genuine kappa != kappa_bar (mod k) test: k=9, p=19, F_{19^9}=F_19[x]/(x^9-2), r=29989, d=36, n=4, kappa=2, kappa_bar=5
  const p9 = 19n, r9 = 29989n, k9 = 9, n9 = 4, d9 = 36;
  assert(isPrime64(r9) && (r9 - 1n) % BigInt(d9) === 0n);
  assert(powMod(p9, 9n, r9) === 1n && powMod(p9, 3n, r9) !== 1n);
  assert(powMod(2n, (p9 - 1n) / 3n, p9) !== 1n, '2 must be non-cube mod 19 so x^9 - 2 is irreducible');
  const mul9 = (a, b) => {
    const c = new Array(9).fill(0n);
    for (let i = 0; i < 9; i++) for (let j = 0; j < 9; j++) {
      const pr = (a[i] * b[j]) % p9;
      c[(i + j) % 9] = (c[(i + j) % 9] + (i + j < 9 ? pr : (2n * pr) % p9)) % p9;
    }
    return c;
  };
  const pow9 = (a, e) => { let res = [1n, 0n, 0n, 0n, 0n, 0n, 0n, 0n, 0n], b = a; while (e > 0n) { if (e & 1n) res = mul9(res, b); b = mul9(b, b); e >>= 1n; } return res; };
  const tr9 = (a) => (9n * a[0]) % p9;
  const w9 = 4n;
  assert(powMod(w9, 9n, p9) === 1n && powMod(w9, 3n, p9) !== 1n);
  const inv9 = powMod(9n, p9 - 2n, p9);
  const toNormal9 = (X) => Array.from({ length: 9 }, (_, u) => {
    let s = 0n;
    for (let j = 0; j < 9; j++) s = (s + X[j] * powMod(w9, BigInt((9 - ((u * j) % 9)) % 9), p9)) % p9;
    return (s * inv9) % p9;
  });
  const toDual9 = (Z) => Array.from({ length: 9 }, (_, v) => {
    let s = Z[0];
    for (let j = 1; j < 9; j++) s = (s + 2n * powMod(w9, BigInt((v * j) % 9), p9) * Z[9 - j]) % p9;
    return (9n * s) % p9;
  });
  const cof9 = (p9 ** 9n - 1n) / r9;
  const g9 = pow9([1n, 1n, 0n, 0n, 0n, 0n, 0n, 0n, 0n], cof9);
  assert(g9.some((v, i) => v !== (i === 0 ? 1n : 0n)));
  assert.deepStrictEqual(pow9(g9, r9), [1n, 0n, 0n, 0n, 0n, 0n, 0n, 0n, 0n]);
  let omega9 = 0n;
  for (let cand = 2n; cand < r9; cand++) {
    const w = powMod(cand, (r9 - 1n) / BigInt(d9), r9);
    if (powMod(w, 18n, r9) !== 1n && powMod(w, 12n, r9) !== 1n && powMod(w, 8n, r9) === p9 % r9) { omega9 = w; break; }
  }
  assert(omega9 !== 0n, 'Failed to find k=9 omega with kappa = 2 != kappa_bar = 5');
  const kappa9 = 2, kBar9 = 5;
  assert((kappa9 * kBar9) % 9 === 1 && kappa9 !== kBar9);
  const aSec9 = 13579n, al9 = 4321n, be9 = 8765n;
  const z9 = pow9(g9, aSec9);
  const aNorm9 = Array.from({ length: n9 }, (_, i) => toNormal9(pow9(g9, (al9 * powMod(omega9, BigInt(i), r9)) % r9)));
  const bDual9 = Array.from({ length: n9 }, (_, i) => toDual9(pow9(z9, (be9 * powMod(omega9, BigInt(i), r9)) % r9)));
  const Q9 = 11953n;
  assert(isPrime64(Q9) && (Q9 - 1n) % 72n === 0n && Q9 > BigInt(d9) * (p9 - 1n) * (p9 - 1n));
  const zeta9 = findOrderRoot(9, Q9);
  const zeta9Inv = powMod(zeta9, 8n, Q9), inv9Q = powMod(9n, Q9 - 2n, Q9);
  const runFolded9 = (kap, kbar) => {
    const Schan = Array.from({ length: k9 }, () => new Array(n9).fill(0n));
    for (let w = 0; w < k9; w++) {
      const gammaW = powMod(zeta9, BigInt(posMod(-w * kbar, k9)), Q9);
      const gammaWInv = powMod(gammaW, Q9 - 2n, Q9);
      const hatA = [], hatB = [];
      for (let i = 0; i < n9; i++) {
        let sA = 0n, sB = 0n;
        for (let u = 0; u < k9; u++) {
          sA = (sA + aNorm9[i][u] * powMod(zeta9, BigInt((w * u) % k9), Q9)) % Q9;
          sB = (sB + bDual9[i][u] * powMod(zeta9Inv, BigInt((w * u) % k9), Q9)) % Q9;
        }
        hatA.push(sA); hatB.push(sB);
      }
      const Arev = [hatA[0], (gammaW * hatA[3]) % Q9, (gammaW * hatA[2]) % Q9, (gammaW * hatA[1]) % Q9];
      for (let i = 0; i < n9; i++) for (let j = 0; j < n9; j++) {
        const pr = (Arev[i] * hatB[j]) % Q9;
        Schan[w][(i + j) % n9] = (Schan[w][(i + j) % n9] + (i + j < n9 ? pr : (pr * gammaWInv) % Q9)) % Q9;
      }
    }
    const out = new Array(d9).fill(0n);
    for (let r0 = 0; r0 < k9; r0++) for (let j0 = 0; j0 < n9; j0++) {
      let val = 0n;
      for (let w = 0; w < k9; w++) val = (val + Schan[w][j0] * powMod(zeta9Inv, BigInt((w * r0) % k9), Q9)) % Q9;
      out[(j0 + r0 * kap * n9) % d9] = ((val * inv9Q) % Q9) % p9;
    }
    return out;
  };
  const got9 = runFolded9(kappa9, kBar9);
  const wrongSwap = runFolded9(kBar9, kappa9);
  let swapDiffs = 0;
  for (let j = 0; j < d9; j++) {
    const eJ = (al9 + be9 * aSec9 * powMod(omega9, BigInt(j), r9)) % r9;
    let oracle = 0n;
    for (let i = 0; i < n9; i++) oracle = (oracle + tr9(pow9(g9, (eJ * powMod(omega9, BigInt(i), r9)) % r9))) % p9;
    assert.strictEqual(got9[j], oracle, `k=9 kappa=2, kbar=5 mismatch at j=${j}`);
    if (wrongSwap[j] !== oracle) swapDiffs++;
  }
  assert(swapDiffs > 0, 'Swapping kappa and kappa_bar must fail on k=9');
  console.log(`PASSED Thm 3.2 [k=9 kappa!=kappa_bar]: kappa=2, kappa_bar=5 (mod 9) on (r=29989, p=19, d=36, n=4) exact (0/36 errs; swapped kappa<->kbar fails on ${swapDiffs}/36 shifts).`);
}

function verifyOddComplexParsevalAndSentinel() {
  const r = 61, p = 13, d = 3, NC = 20;
  const H = [1, 13, 47]; // 13^3 = 2197 = 36*61 + 1 => ord_61(13) = 3 = d (odd)
  const Q = [];
  let q = 1;
  for (let i = 0; i < NC; i++) { Q.push(q); q = (q * 2) % r; }
  const etaC = (c) => {
    let re = 0, im = 0;
    for (const h of H) {
      const ang = (2 * Math.PI * ((c * h) % r)) / r;
      re += Math.cos(ang);
      im += Math.sin(ang);
    }
    return [re, im];
  };
  const sumZeroSq = Q.reduce((acc, c) => {
    const [re, im] = etaC(c);
    return acc + (re - d) ** 2 + im ** 2;
  }, 0);
  assert(Math.abs(sumZeroSq - r * (d + 1)) < 1e-9, `Odd-d complex zero-sentinel norm ${sumZeroSq} != ${r * (d + 1)}`);
  const minAvgDiff = (2 * r * d) / (r - 1);
  const vecs = [
    Array.from({ length: NC }, (_, i) => (i === 0 ? 1 : 0)),
    Array.from({ length: NC }, (_, i) => (i === 0 ? 1 : (i === 1 ? -1 : 0))),
  ];
  for (let vi = 0; vi < vecs.length; vi++) {
    const vec = vecs[vi];
    const vals = Q.map((s) => {
      let re = 0, im = 0;
      for (let ci = 0; ci < NC; ci++) {
        if (vec[ci] === 0) continue;
        const [er, ei] = etaC((s * Q[ci]) % r);
        re += vec[ci] * er;
        im += vec[ci] * ei;
      }
      return [re, im];
    });
    const meanR = vals.reduce((a, v) => a + v[0], 0) / NC;
    const meanI = vals.reduce((a, v) => a + v[1], 0) / NC;
    const empVar = vals.reduce((a, v) => a + (v[0] - meanR) ** 2 + (v[1] - meanI) ** 2, 0) / NC;
    const sumA = vec.reduce((a, b) => a + b, 0);
    const sumA2 = vec.reduce((a, b) => a + b * b, 0);
    const exactVar = ((r * d) / (r - 1)) * (sumA2 - (sumA * sumA) / NC);
    const minVar = ((r * d) / (r - 1)) * (1 - 1 / NC);
    assert(Math.abs(empVar - exactVar) < 1e-9);
    assert(empVar >= minVar - 1e-9);
    if (vi === 1) assert(empVar > minVar + 0.5, 'Non-optimal odd-d vector should strictly exceed minVar');
    let maxShiftAvg = 0;
    for (let gIdx = 1; gIdx < NC; gIdx++) {
      let shiftSum = 0;
      for (let i = 0; i < NC; i++) {
        const j = (i + gIdx) % NC;
        shiftSum += (vals[i][0] - vals[j][0]) ** 2 + (vals[i][1] - vals[j][1]) ** 2;
      }
      maxShiftAvg = Math.max(maxShiftAvg, shiftSum / NC);
    }
    assert(maxShiftAvg >= ((2 * NC) / (NC - 1)) * exactVar - 1e-9);
    if (vi === 0) assert(Math.abs(maxShiftAvg - minAvgDiff) < 1e-9);
    if (vi === 1) assert(maxShiftAvg > minAvgDiff + 0.5, 'Non-optimal odd-d vector should strictly exceed minAvgDiff');
  }
  console.log(`PASSED Prop 2.3 & Thm 4.2 [Odd-d Complex]: zero-sentinel norm=${r * (d + 1)} exact & per-shift complex Parseval verified on (r=61, d=3).`);
}

// Theorem 3.2 pure non-smooth prime-n linear NTT folding (n_1 = 1, prime n = 13, P = 32 = 2^5 < 4n)
// All 3 CRT primes satisfy 96 = lcm(3, 32) | (q_s - 1) AND 13 nmid (q_s - 1), proving no length-13 NTT is used.
function verifyNonSmoothPrimeN() {
  const p = 701n, r = 492103n, k = 3, n = 13, d = k * n, P = 32;
  assert.strictEqual(p * p + p + 1n, r);
  assert(isPrime64(p) && isPrime64(r) && isPrime64(BigInt(n)));
  assert.strictEqual((r - 1n) % BigInt(d), 0n);
  assert(P >= 2 * n - 1 && P < 4 * n);

  // Build F_{p^3} = F_p[u]/(u^3 + u + cIrr), generator g of mu_r, and normal/dual converters
  const { add3, pow3, g, toNormal, toDual } = buildFp3NormalContext(p, r, 1n);

  // Order-39 root omega in F_r^*, p = omega^{13*kappa} mod r
  const omega = findOrderRoot(d, r);
  const omegaN = powMod(omega, BigInt(n), r);
  const kappa = p % r === omegaN ? 1 : (p % r === mod(omegaN * omegaN, r) ? 2 : 0);
  assert(kappa === 1 || kappa === 2, 'p must generate Frobenius subgroup of order 3 inside H');
  const kappaBar = kappa; // since 1^-1 = 1 and 2^-1 = 2 mod 3
  assert.strictEqual(powMod(p, BigInt(kappaBar), r), omegaN);

  const THDirect = (x) => {
    let sum = [0n, 0n, 0n], curH = 1n;
    for (let i = 0; i < d; i++) {
      sum = add3(sum, pow3(x, curH));
      curH = (curH * omega) % r;
    }
    assert(sum[1] === 0n && sum[2] === 0n);
    return sum[0];
  };

  // Three CRT primes with 96 | (q_s - 1) and 13 nmid (q_s - 1)
  const qs = [577n, 673n, 769n];
  let Qtot = 1n;
  for (const q of qs) {
    assert(isPrime64(q), `CRT prime ${q} not prime`);
    assert.strictEqual((q - 1n) % 96n, 0n, `96 must divide ${q}-1`);
    assert.notStrictEqual((q - 1n) % BigInt(n), 0n, `prime n=${n} must NOT divide ${q}-1`);
    Qtot *= q;
  }
  assert(Qtot > 2n * BigInt(d) * (p - 1n) * (p - 1n), 'Insufficient CRT headroom');

  // Centered lifts for leaf normal/dual coordinates
  const halfP = (p - 1n) / 2n;
  const center = (x) => (x > halfP ? x - p : x);
  const aSecret = 123457n, alpha = 777n, beta = 333n;
  const z = pow3(g, aSecret);
  const aNorm = Array.from({ length: n }, (_, m) => {
    const om = powMod(omega, BigInt(m), r);
    return toNormal(pow3(g, mod(alpha * om, r))).map(center);
  });
  const bDual = Array.from({ length: n }, (_, m) => {
    const om = powMod(omega, BigInt(m), r);
    return toDual(pow3(z, mod(beta * om, r))).map(center);
  });

  // Radix-2 length-32 NTT over F_q
  const ntt32 = makeRadix2NttBig(P);

  // Run per-prime pure power-of-2 linear NTT + folding mod (Y^{13} - alpha_w^{-1}) + Explicit-CRT
  const sumModP = new Array(d).fill(0n);
  const quotAcc = new Array(d).fill(0);
  const QmodP = Qtot % p;
  for (const q of qs) {
    const z3 = findOrderRoot(3, q);
    const z3Inv = powMod(z3, 2n, q);
    const wP = findOrderRoot(P, q);
    const wPInv = powMod(wP, BigInt(P - 1), q);
    const inv3 = powMod(3n, q - 2n, q);
    const Ms = Qtot / q;
    const MsModP = Ms % p;
    const invMs = powMod(Ms % q, q - 2n, q);

    // Channel DFTs (size k = 3)
    const Ahat = Array.from({ length: k }, () => new Array(n).fill(0n));
    const Bhat = Array.from({ length: k }, () => new Array(n).fill(0n));
    for (let m = 0; m < n; m++) {
      for (let w = 0; w < k; w++) {
        let sA = 0n, sB = 0n;
        for (let c = 0; c < k; c++) {
          const zPlus = powMod(z3, BigInt((w * c) % k), q);
          const zMinus = powMod(z3Inv, BigInt((w * c) % k), q);
          sA = mod(sA + mod(aNorm[m][c], q) * zPlus, q);
          sB = mod(sB + mod(bDual[m][c], q) * zMinus, q);
        }
        Ahat[w][m] = sA;
        Bhat[w][m] = sB;
      }
    }

    // Channel-wise length-32 linear NTT product folded mod (Y^13 - alpha_w^{-1})
    const Sw = Array.from({ length: k }, () => new Array(n).fill(0n));
    for (let w = 0; w < k; w++) {
      const alphaW = powMod(z3Inv, BigInt((w * kappaBar) % k), q); // wrap factor on m + t >= n
      const alphaWInv = powMod(alphaW, 2n, q);
      const U = new Array(P).fill(0n);
      const V = new Array(P).fill(0n);
      U[0] = Ahat[w][0];
      for (let m = 1; m < n; m++) U[n - m] = (alphaW * Ahat[w][m]) % q;
      for (let m = 0; m < n; m++) V[m] = Bhat[w][m];
      const fU = ntt32(U, q, wP, false);
      const fV = ntt32(V, q, wP, false);
      const C = ntt32(fU.map((u, idx) => (u * fV[idx]) % q), q, wPInv, true);
      for (let t = 0; t < n; t++) {
        Sw[w][t] = (C[t] + alphaWInv * C[t + n]) % q;
      }
    }

    // Inverse size-k channel DFT and Explicit-CRT accumulation
    for (let u = 0; u < k; u++) {
      for (let t = 0; t < n; t++) {
        let val = 0n;
        for (let w = 0; w < k; w++) {
          val = (val + Sw[w][t] * powMod(z3Inv, BigInt((w * kappaBar * u) % k), q)) % q;
        }
        val = (val * inv3) % q;
        let ys = (val * invMs) % q;
        if (ys > q / 2n) ys -= q;
        const j = u * n + t;
        sumModP[j] = mod(sumModP[j] + mod(ys, p) * MsModP, p);
        quotAcc[j] += Number(ys) / Number(q);
      }
    }
  }

  for (let j = 0; j < d; j++) {
    const rec = mod(sumModP[j] - BigInt(Math.round(quotAcc[j])) * QmodP, p);
    const eJ = mod(alpha + beta * aSecret * powMod(omega, BigInt(j), r), r);
    assert.strictEqual(rec, THDirect(pow3(g, eJ)), `Pure non-smooth prime-n=13 mismatch at shift j=${j}`);
  }
  console.log(`PASSED Thm 3.2 [Pure Non-Smooth Prime-n]: n_1=1, prime n=${n} (13 nmid q_s-1), P=${P} linear NTT folding -> 0/${d} errors.`);
}

// Remark 3.4: Partial-Frobenius k_0 = gcd(k, d) < k invariance (T_H in F_{p^f} \ F_p, max rho <= rho_0,
// and exact k_0-orbit Frobenius-folded correlation over F_{p^f}) on (p=29, r=421, k=4, d=6, k_0=2, f=2).
function verifyRemarkK0PartialFrob() {
  const p = 29n, r = 421n, k = 4, d = 6, k0 = 2, f = 2, nOrb = d / k0;
  const NC = Number((r - 1n) / BigInt(d)); // 70
  assert(isPrime64(p) && isPrime64(r));
  assert.strictEqual(powMod(p, 4n, r), 1n);
  assert.strictEqual(powMod(p, 2n, r), r - 1n); // ord_r(p) = 4

  // F_{29^4} = F_{29}[w]/(w^4 - 2), since 2 is a QNR mod 29 and 29 = 1 mod 4
  const beta = 2n;
  assert.strictEqual(powMod(beta, (p - 1n) / 2n, p), p - 1n);
  const add4 = (a, b) => [mod(a[0] + b[0], p), mod(a[1] + b[1], p), mod(a[2] + b[2], p), mod(a[3] + b[3], p)];
  const mul4 = (a, b) => {
    const out = [0n, 0n, 0n, 0n];
    for (let i = 0; i < 4; i++) for (let j = 0; j < 4; j++) {
      const pr = a[i] * b[j];
      if (i + j < 4) out[i + j] = mod(out[i + j] + pr, p);
      else out[i + j - 4] = mod(out[i + j - 4] + beta * pr, p);
    }
    return out;
  };
  const pow4 = (a, e) => {
    let res = [1n, 0n, 0n, 0n], b = a;
    while (e > 0n) { if (e & 1n) res = mul4(res, b); b = mul4(b, b); e >>= 1n; }
    return res;
  };
  const z4 = powMod(beta, (p - 1n) / 4n, p); // w^p = z4 * w, z4^2 = -1 mod 29
  assert.strictEqual(mod(z4 * z4, p), p - 1n);
  const frob4 = (a) => [a[0], mod(a[1] * z4, p), mod(-a[2], p), mod(-a[3] * z4, p)];

  // Generator g of mu_421 subset F_{29^4}^*
  const cof = (p ** 4n - 1n) / r;
  let g = [1n, 0n, 0n, 0n];
  for (let t = 1n; t < 29n; t++) {
    const cand = pow4([t, 1n, 0n, 0n], cof);
    if (cand[0] !== 1n || cand[1] !== 0n || cand[2] !== 0n || cand[3] !== 0n) { g = cand; break; }
  }
  assert.deepStrictEqual(pow4(g, r), [1n, 0n, 0n, 0n]);
  assert.deepStrictEqual(frob4(g), pow4(g, p), 'frob4(g) must equal g^p');
  assert.deepStrictEqual(frob4(frob4(g)), pow4(g, p * p), 'frob4^2(g) must equal g^{p^2}');

  // Primitive root gr mod r, subgroup H = <omega> of order d = 6
  const gr = findPrimitiveRoot(r);
  const omega = powMod(gr, (r - 1n) / BigInt(d), r);
  const H = Array.from({ length: d }, (_, i) => powMod(omega, BigInt(i), r));
  assert(H.includes(powMod(p, 2n, r)), 'p^f must lie in H');
  assert(!H.includes(p % r), 'p must NOT lie in H when k_0 < k');

  const TH = (x) => {
    let s = [0n, 0n, 0n, 0n];
    for (const h of H) s = add4(s, pow4(x, h));
    assert(s[1] === 0n && s[3] === 0n, 'T_H must lie in F_{p^f} = F_p[w^2]');
    return [s[0], s[2]]; // coordinates in F_{p^2} = F_p[w^2]/( (w^2)^2 - 2 )
  };

  // Evaluate T_H across all N_C = 70 cosets, verify T_H in F_{p^f} \ F_p, Galois equivariance, and max rho <= rho_0
  const vals = new Array(NC);
  let nonFpCount = 0;
  let curC = 1n;
  for (let i = 0; i < NC; i++) {
    vals[i] = TH(pow4(g, curC));
    if (vals[i][1] !== 0n) nonFpCount++;
    curC = (curC * gr) % r;
  }
  assert(nonFpCount > NC / 2, `Expected most cosets in F_{p^f} \\ F_p, got ${nonFpCount}/${NC}`);

  // Verify T_H(g^{p*c}) = sigma(T_H(g^c)) = [a_0, -a_2]
  let dlogP = -1;
  curC = 1n;
  for (let e = 0; e < Number(r - 1n); e++) {
    if (curC === p % r) { dlogP = e % NC; break; }
    curC = (curC * gr) % r;
  }
  assert(dlogP > 0, 'pH must be a nontrivial coset in Q');
  for (let i = 0; i < NC; i++) {
    const shifted = vals[(i + dlogP) % NC];
    assert.deepStrictEqual(shifted, [vals[i][0], mod(-vals[i][1], p)], 'T_H(g^{pc}) != sigma(T_H(g^c))');
  }

  // Empirical collision rate max_{gamma != 1} rho(gamma) <= rho_0(d, p)
  const rho0 = Math.log2((2 * Number(r) * d) / (Number(r) - 1)) / (2 * Math.log2(Number(p)));
  let maxRho = 0;
  for (let gIdx = 1; gIdx < NC; gIdx++) {
    let hits = 0;
    for (let i = 0; i < NC; i++) {
      const a = vals[i], b = vals[(i + gIdx) % NC];
      if (a[0] === b[0] && a[1] === b[1]) hits++;
    }
    maxRho = Math.max(maxRho, hits / NC);
  }
  assert(maxRho <= rho0 + 1e-12, `Remark 3.4 collision bound violated: ${maxRho} > ${rho0}`);

  // Verify exact k_0=2 Frobenius-folded cyclic correlation over F_{p^f} = F_{29^2} (n' = 3 orbits of length 2)
  // Using F_{p^4} = F_{p^2}[w]/(w^2 - u) with tau = sigma^2: w |-> -w, Tr_{F_{p^4}/F_{p^2}}(X * tau^u(Y))
  // = 2 * (X_ev * Y_ev + (-1)^u * u * X_od * Y_od), where X = X_ev + X_od * w (X_ev=[x0,x2], X_od=[x1,x3] in F_{p^2}).
  const addF2 = (x, y) => [mod(x[0] + y[0], p), mod(x[1] + y[1], p)];
  const mulF2 = (x, y) => [mod(x[0] * y[0] + beta * x[1] * y[1], p), mod(x[0] * y[1] + x[1] * y[0], p)];
  const mulU = (x) => [mod(beta * x[1], p), x[0]]; // multiply by w^2 in F_{p^2}
  const aSec = 173n, al = 31n, be = 59n;
  const z = pow4(g, aSec);
  const Aev = [], Aod = [], Bev = [], Bod = [];
  for (let m = 0; m < nOrb; m++) {
    const om = powMod(omega, BigInt(m), r);
    const Am = pow4(g, mod(al * om, r));
    const Bm = pow4(z, mod(be * om, r));
    Aev.push([Am[0], Am[2]]);
    Aod.push([Am[1], Am[3]]);
    Bev.push([Bm[0], Bm[2]]);
    Bod.push([Bm[1], Bm[3]]);
  }
  // omega^3 = -1 = p^2 mod r => tau(Bm) = B_{m+3}: channel 0 is cyclic (+1), channel 1 is negacyclic (-1) over F_{p^2}
  for (let u = 0; u < k0; u++) {
    for (let t = 0; t < nOrb; t++) {
      let sEv = [0n, 0n], sOd = [0n, 0n];
      for (let m = 0; m < nOrb; m++) {
        const idx = (m + t) % nOrb;
        const wrap = m + t >= nOrb;
        sEv = addF2(sEv, mulF2(Aev[m], Bev[idx]));
        const odProd = mulU(mulF2(Aod[m], Bod[idx]));
        sOd = addF2(sOd, wrap ? [mod(-odProd[0], p), mod(-odProd[1], p)] : odProd);
      }
      const signedOd = u === 0 ? sOd : [mod(-sOd[0], p), mod(-sOd[1], p)];
      const folded = addF2(sEv, signedOd).map((v) => mod(2n * v, p));
      const j = u * nOrb + t;
      const eJ = mod(al + be * aSec * powMod(omega, BigInt(j), r), r);
      assert.deepStrictEqual(folded, TH(pow4(g, eJ)), `Remark 3.4 k_0-orbit correlation mismatch at shift j=${j}`);
    }
  }
  console.log(
    `PASSED Rem 3.4 [Partial Frobenius k_0=${k0} < k=${k}]: ${nonFpCount}/${NC} cosets in F_{p^${f}}\\F_p, ` +
    `max rho=${maxRho.toFixed(4)} <= rho_0=${rho0.toFixed(4)}, & k_0-orbit correlation over F_{p^${f}} -> 0/${d} errors.`
  );
}

// Section 5 algebraic obstruction checks:
//   - Theorem 5.1:     DFT frequency-block specialization nonsingularity of stacked circulant minors B_{I,C}
//   - Theorem 5.2:     Exact Berlekamp-Massey minimal linear recurrence degrees (d, d+1, 2d, 2d+1) over F_p
//   - Theorem 5.3:     F_p-cyclic code generator polynomial g_{c_1}(X) in F_p[X] dividing X^r - 1
//   - Proposition 5.7: Nonsplit Cartan norm-shell preservation & exact (r-1) shells / (r^2-1)/d orbits
function verifySection5Obstructions() {
  // 1. Theorem 5.1: Stacked circulant B = (Circ(Z_0); Circ(Z_1)) minor nonsingularity via frequency-block specialization
  {
    const q = 13n, d = 6;
    const zeta = findOrderRoot(d, q);
    const invD = powMod(BigInt(d), q - 2n, q);
    // Determinant over F_q via exact Gaussian elimination
    const detMod = (M) => {
      const n = M.length;
      const A = M.map((row) => row.map((v) => mod(v, q)));
      let det = 1n;
      for (let col = 0; col < n; col++) {
        let piv = col;
        while (piv < n && A[piv][col] === 0n) piv++;
        if (piv === n) return 0n;
        if (piv !== col) { [A[col], A[piv]] = [A[piv], A[col]]; det = mod(-det, q); }
        det = (det * A[col][col]) % q;
        const inv = powMod(A[col][col], q - 2n, q);
        for (let i = col + 1; i < n; i++) {
          const f = (A[i][col] * inv) % q;
          for (let j = col; j < n; j++) A[i][j] = mod(A[i][j] - f * A[col][j], q);
        }
      }
      return det;
    };
    const cases = [
      { I0: [0, 3], I1: [1, 2, 5], C: [0, 2, 3, 4, 5] },
      { I0: [1, 4, 5], I1: [0, 2, 3], C: [0, 1, 2, 3, 4, 5] },
    ];
    for (const { I0, I1, C } of cases) {
      const s0 = I0.length, s1 = I1.length, s = s0 + s1;
      assert.strictEqual(C.length, s);
      const K0 = Array.from({ length: s0 }, (_, i) => i);
      const K1 = Array.from({ length: s1 }, (_, i) => s0 + i);
      const invDftInd = (Kset) => Array.from({ length: d }, (_, m) => {
        let acc = 0n;
        for (const k of Kset) acc = (acc + powMod(zeta, BigInt(posMod(-m * k, d)), q)) % q;
        return (acc * invD) % q;
      });
      const Z0 = invDftInd(K0), Z1 = invDftInd(K1);
      const rowOfCirc = (Z, i) => C.map((j) => Z[posMod(i - j, d)]);
      const BIC = [...I0.map((i) => rowOfCirc(Z0, i)), ...I1.map((i) => rowOfCirc(Z1, i))];
      // Verify exact factorization B_{I,C} = (B F^{-1})_{I,K} * F_{K,C}
      const BFInvIK = [
        ...I0.map((i) => Array.from({ length: s }, (_, k) => (k < s0 ? (invD * powMod(zeta, BigInt(posMod(-i * k, d)), q)) % q : 0n))),
        ...I1.map((i) => Array.from({ length: s }, (_, k) => (k >= s0 ? (invD * powMod(zeta, BigInt(posMod(-i * k, d)), q)) % q : 0n))),
      ];
      const FKC = Array.from({ length: s }, (_, k) => C.map((c) => powMod(zeta, BigInt((k * c) % d), q)));
      for (let i = 0; i < s; i++) {
        for (let j = 0; j < s; j++) {
          let sum = 0n;
          for (let k = 0; k < s; k++) sum = (sum + BFInvIK[i][k] * FKC[k][j]) % q;
          assert.strictEqual(sum, BIC[i][j], 'Thm 5.1 B_{I,C} != (B F^{-1})_{I,K} F_{K,C}');
        }
      }
      assert.notStrictEqual(detMod(BIC), 0n, 'Thm 5.1 frequency-block specialized minor must be nonsingular');
    }
  }

  // 2 & 3. Theorems 5.2 & 5.3 on (r = 19, p = 7, k = 3, d = 3) in F_{7^3} = F_7[u]/(u^3 - 2)
  {
    const r = 19n, p = 7n, d = 3n;
    const { add3, mul3, pow3 } = makeFp3Cubic(p, 2n);
    const g = pow3([1n, 1n, 0n], (p ** 3n - 1n) / r);
    assert(g[0] !== 1n || g[1] !== 0n || g[2] !== 0n);
    assert.deepStrictEqual(pow3(g, r), [1n, 0n, 0n]);
    const omega = powMod(2n, (r - 1n) / d, r); // order 3 mod 19 (7)
    const H = [1n, omega, (omega * omega) % r];
    const TH = (exp) => {
      let s = [0n, 0n, 0n];
      for (const h of H) s = add3(s, pow3(g, mod(exp * h, r)));
      assert(s[1] === 0n && s[2] === 0n);
      return s[0];
    };
    // Exact Berlekamp-Massey over F_p
    const bmDegree = (seq) => {
      let C = [1n], B = [1n], L = 0, m = 1, b = 1n;
      for (let n = 0; n < seq.length; n++) {
        let disc = 0n;
        for (let i = 0; i <= L; i++) disc = mod(disc + C[i] * seq[n - i], p);
        if (disc === 0n) { m++; continue; }
        const T = C.slice();
        const coef = mod(disc * powMod(b, p - 2n, p), p);
        while (C.length < B.length + m) C.push(0n);
        for (let i = 0; i < B.length; i++) C[i + m] = mod(C[i + m] - coef * B[i], p);
        if (2 * L <= n) { L = n + 1 - L; B = T; b = disc; m = 1; } else { m++; }
      }
      return L;
    };
    const uExp = 3n, vExp = 5n; // x_j = g^{u + v*j}
    const seq1 = Array.from({ length: 19 }, (_, j) => TH(uExp + vExp * BigInt(j)));
    const seq1c = seq1.map((v) => mod(v + 3n, p));
    const seq2 = Array.from({ length: 19 }, (_, j) => mod(2n * TH(uExp + vExp * BigInt(j)) + 5n * TH(2n * (uExp + vExp * BigInt(j))), p));
    const seq2c = seq2.map((v) => mod(v + 4n, p));
    assert.strictEqual(bmDegree(seq1), 3, 'Thm 5.2: T_H must have exact minimal recurrence degree d=3');
    assert.strictEqual(bmDegree(seq1c), 4, 'Thm 5.2: c0 + T_H must have exact minimal recurrence degree d+1=4');
    assert.strictEqual(bmDegree(seq2), 6, 'Thm 5.2: 2-shift sum must have exact minimal recurrence degree 2d=6');
    assert.strictEqual(bmDegree(seq2c), 7, 'Thm 5.2: c0 + 2-shift sum must have exact minimal recurrence degree 2d+1=7');

    // Theorem 5.3: generator polynomial g_{c1}(X) = prod_{h in H} (X - g^{c1*h}) lies in F_p[X] and divides X^r - 1
    const polyMul3 = (A, B) => {
      const out = Array.from({ length: A.length + B.length - 1 }, () => [0n, 0n, 0n]);
      for (let i = 0; i < A.length; i++) for (let j = 0; j < B.length; j++) out[i + j] = add3(out[i + j], mul3(A[i], B[j]));
      return out;
    };
    const polyModFp = (A, B) => {
      const rem = A.slice();
      const db = B.length - 1;
      const invLb = powMod(B[db], p - 2n, p);
      for (let i = rem.length - 1; i >= db; i--) {
        if (rem[i] === 0n) continue;
        const c = (rem[i] * invLb) % p;
        for (let j = 0; j <= db; j++) rem[i - db + j] = mod(rem[i - db + j] - c * B[j], p);
      }
      return rem.slice(0, db);
    };
    const xrMinus1 = Array.from({ length: Number(r) + 1 }, (_, i) => (i === 0 ? p - 1n : (i === Number(r) ? 1n : 0n)));
    for (let ci = 0; ci < 6; ci++) {
      const c1 = powMod(2n, BigInt(ci), r);
      let gPoly = [[1n, 0n, 0n]];
      for (const h of H) {
        const root = pow3(g, (c1 * h) % r);
        const negRoot = [mod(-root[0], p), mod(-root[1], p), mod(-root[2], p)];
        gPoly = polyMul3(gPoly, [negRoot, [1n, 0n, 0n]]);
      }
      for (const coeff of gPoly) {
        assert(coeff[1] === 0n && coeff[2] === 0n, `Thm 5.3: g_{c1}(X) coefficient not in F_p for c1=${c1}`);
      }
      const gFp = gPoly.map((c) => c[0]);
      assert(polyModFp(xrMinus1, gFp).every((v) => v === 0n), `Thm 5.3: g_{c1}(X) does not divide X^r - 1`);
      // Verify codeword P(X) = (X + X^7 + X^11) - T_H(g^{c1}) lies in C_H (divisible by g_{c1}(X))
      const Pcode = new Array(Number(r)).fill(0n);
      for (const h of H) Pcode[Number(h)] = 1n;
      Pcode[0] = mod(-TH(c1), p);
      assert(polyModFp(Pcode, gFp).every((v) => v === 0n), 'Thm 5.3: P(X) not a valid codeword of C_H');
    }
  }

  // 4. Proposition 5.7: Nonsplit Cartan norm shells on r = 19, d = 5 | (r + 1) = 20, QNR Delta = 2
  {
    const r = 19n, d = 5n, delta = 2n;
    assert.strictEqual(powMod(delta, (r - 1n) / 2n, r), r - 1n, 'Delta=2 must be QNR mod 19');
    const { mul2, pow2 } = makeFp2(r, delta);
    const norm = (z) => mod(z[0] * z[0] - delta * z[1] * z[1], r);
    // Find exact order-5 element gamma in mu_{20} subset F_{19^2}^*
    let gamma = null;
    for (let x = 1n; x < r && !gamma; x++) {
      for (let y = 1n; y < r; y++) {
        const cand = pow2([x, y], (r * r - 1n) / d);
        if ((cand[0] !== 1n || cand[1] !== 0n) && pow2(cand, d)[0] === 1n && pow2(cand, d)[1] === 0n) {
          gamma = cand; break;
        }
      }
    }
    assert(gamma !== null && norm(gamma) === 1n, 'Prop 5.7: gamma must lie in mu_{r+1} with norm 1');
    const shellCounts = new Map();
    const visited = new Set();
    let orbitCount = 0;
    for (let x = 0n; x < r; x++) {
      for (let y = 0n; y < r; y++) {
        if (x === 0n && y === 0n) continue;
        const nVal = norm([x, y]);
        assert.notStrictEqual(nVal, 0n);
        shellCounts.set(nVal, (shellCounts.get(nVal) || 0) + 1);
        const key = `${x},${y}`;
        if (!visited.has(key)) {
          let cur = [x, y];
          let orbSize = 0;
          for (let t = 0; t < Number(d); t++) {
            assert.strictEqual(norm(cur), nVal, 'Prop 5.7: H_0 action must preserve norm shell');
            const ck = `${cur[0]},${cur[1]}`;
            assert(!visited.has(ck), 'Prop 5.7: unexpected short orbit');
            visited.add(ck);
            cur = mul2(cur, gamma);
            orbSize++;
          }
          assert.deepStrictEqual(cur, [x, y]);
          assert.strictEqual(orbSize, Number(d));
          orbitCount++;
        }
      }
    }
    assert.strictEqual(shellCounts.size, Number(r - 1n));
    for (const cnt of shellCounts.values()) assert.strictEqual(cnt, Number(r + 1n));
    assert.strictEqual(orbitCount, Number((r * r - 1n) / d));
  }
  console.log('PASSED Sec 5 [Algebraic Obstructions]: Thm 5.1 DFT minor nonsingularity, Thm 5.2 BM degrees (3,4,6,7), Thm 5.3 F_7-cyclic code g_{c1}(X), & Prop 5.7 Cartan (18 shells, 72 orbits).');
}

module.exports = {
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
};
