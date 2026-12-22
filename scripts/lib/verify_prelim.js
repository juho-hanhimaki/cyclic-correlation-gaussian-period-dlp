'use strict';

/**
 * Preliminaries verification (Section 2):
 *   - Proposition 2.1(1)-(2): Matrix orthogonality M^2 = r*I - d*J (even d) & M^2 = r*P_{-1} - d*J (odd d),
 *                             explicit inverse M^{-1} = r^{-1}(P_{-1}M - dJ), and max rho(gamma) <= rho_0(d, p)
 *   - Proposition 2.2:        Exact Z[zeta_19] monogenic index |disc(P_H)| = 77^2 * 19^5 & empirical BN vs BLS scaling audit
 *   - Proposition 2.3:        Variance-Parseval sharpness in O_{K_H} \ Z
 *   - Lemma 2.4:              Circulant M~_{C1,C2} = T_H(g^{C2*C1^-1}) literal Gauss-sum eigenvalues in char p and over C
 */

const assert = require('assert');
const { mod, powMod, isqrt, isPrime64, makeFp2, makeFp3Cubic, findPrimitiveRoot } = require('./math');

// =========================================================================
// 1. PROPOSITION 2.1(1)-(2): MATRIX ORTHOGONALITY & COLLISION BOUND
// =========================================================================
function verifyProp21Orthogonality() {
  // Case A: Even d — (r=127, p=19, d=6): 19^3 = 1 mod 127 => k = ord_127(19) = 3 | 6 = d, N_C = 21
  {
    const r = 127n, p = 19n, d = 6n;
    assert.strictEqual(powMod(p, 3n, r), 1n);
    const NC = Number((r - 1n) / d);
    const gr = findPrimitiveRoot(r);
    const omega = powMod(gr, (r - 1n) / d, r);
    const H = Array.from({ length: Number(d) }, (_, i) => powMod(omega, BigInt(i), r));
    const nr = 2n;
    assert.notStrictEqual(powMod(nr, (p - 1n) / 3n, p), 1n);
    const { add3, pow3 } = makeFp3Cubic(p, nr);
    const cof = (p * p * p - 1n) / r;
    let g = [1n, 0n, 0n];
    for (let t = 1n; t < 50n; t++) {
      const cand = pow3([t, 1n, 0n], cof);
      if (cand[0] !== 1n || cand[1] !== 0n || cand[2] !== 0n) { g = cand; break; }
    }
    assert(g[0] !== 1n || g[1] !== 0n || g[2] !== 0n, 'Failed to find nontrivial generator g (even d)');
    assert.deepStrictEqual(pow3(g, r), [1n, 0n, 0n]);
    const TH = (exp) => {
      let s = [0n, 0n, 0n];
      for (const h of H) s = add3(s, pow3(g, (exp * h) % r));
      assert.strictEqual(s[1], 0n);
      assert.strictEqual(s[2], 0n);
      return s[0];
    };
    const reps = Array.from({ length: NC }, (_, i) => powMod(gr, BigInt(i), r));
    const M = Array.from({ length: NC }, (_, i) =>
      Array.from({ length: NC }, (_, j) => TH((reps[i] * reps[j]) % r))
    );
    for (let i = 0; i < NC; i++) {
      for (let j = 0; j < NC; j++) {
        let s = 0n;
        for (let t = 0; t < NC; t++) s = (s + M[i][t] * M[t][j]) % p;
        assert.strictEqual(s, mod((i === j ? r : 0n) - d, p));
      }
    }
    // Verify explicit inverse formula M^{-1} = r^{-1}(M - d*J) for even d
    const invR = powMod(r % p, p - 2n, p);
    for (let i = 0; i < NC; i++) {
      for (let j = 0; j < NC; j++) {
        let s = 0n;
        for (let t = 0; t < NC; t++) s = mod(s + mod(invR * mod(M[i][t] - d, p), p) * M[t][j], p);
        assert.strictEqual(s, i === j ? 1n : 0n);
      }
    }
    let maxRho = 0;
    for (let sh = 1; sh < NC; sh++) {
      let hits = 0;
      for (let c = 0; c < NC; c++) if (M[0][c] === M[0][(c + sh) % NC]) hits++;
      maxRho = Math.max(maxRho, hits / NC);
    }
    const rho0 = Math.log2((2 * Number(r) * Number(d)) / (Number(r) - 1)) / (2 * Math.log2(Number(p)));
    assert(maxRho <= rho0 + 1e-12);
    console.log(`PASSED Prop 2.1 [even d]: M^2 = r*I - d*J & max rho(gamma)=${maxRho.toFixed(3)} <= rho_0=${rho0.toFixed(3)} on (r=127, p=19, d=6, N_C=21).`);
  }

  // Case B: Odd d — (r=61, p=13, d=3, k=3, N_C=20, -1 not in H => M^2 = r*P_{-1} - d*J)
  {
    const r = 61n, p = 13n, d = 3n;
    assert.strictEqual(powMod(p, 3n, r), 1n);
    const NC = Number((r - 1n) / d);
    const gr = 2n;
    const omega = powMod(gr, (r - 1n) / d, r);
    const H = [1n, omega, (omega * omega) % r];
    const nr = 2n;
    assert(powMod(nr, (p - 1n) / 3n, p) !== 1n, 'nr=2 must be a cubic non-residue mod 13');
    const { add3, pow3 } = makeFp3Cubic(p, nr);
    const cof = (p * p * p - 1n) / r;
    let g = [1n, 0n, 0n];
    for (let t = 1n; t < 50n; t++) {
      const cand = pow3([t, 1n, 0n], cof);
      if (cand[0] !== 1n || cand[1] !== 0n || cand[2] !== 0n) { g = cand; break; }
    }
    assert(g[0] !== 1n || g[1] !== 0n || g[2] !== 0n, 'Failed to find nontrivial generator g (odd d)');
    assert.deepStrictEqual(pow3(g, r), [1n, 0n, 0n], 'g must have exact order r=61');
    const TH = (exp) => {
      let s = [0n, 0n, 0n];
      for (const h of H) s = add3(s, pow3(g, (exp * h) % r));
      assert.strictEqual(s[1], 0n);
      assert.strictEqual(s[2], 0n);
      return s[0];
    };
    const reps = Array.from({ length: NC }, (_, i) => powMod(gr, BigInt(i), r));
    const M = Array.from({ length: NC }, (_, i) =>
      Array.from({ length: NC }, (_, j) => TH((reps[i] * reps[j]) % r))
    );
    for (let i = 0; i < NC; i++) {
      for (let j = 0; j < NC; j++) {
        let s = 0n;
        for (let t = 0; t < NC; t++) s = (s + M[i][t] * M[t][j]) % p;
        const isNegCoset = ((i + 10) % NC) === j;
        assert.strictEqual(s, mod((isNegCoset ? r : 0n) - d, p));
      }
    }
    // Verify explicit inverse formula M^{-1} = r^{-1}(P_{-1}*M - d*J) for odd d
    const invROdd = powMod(r % p, p - 2n, p);
    for (let i = 0; i < NC; i++) {
      for (let j = 0; j < NC; j++) {
        let s = 0n;
        for (let t = 0; t < NC; t++) {
          const invIT = mod(invROdd * mod(M[(i + 10) % NC][t] - d, p), p);
          s = mod(s + invIT * M[t][j], p);
        }
        assert.strictEqual(s, i === j ? 1n : 0n);
      }
    }
    let maxRho = 0;
    for (let sh = 1; sh < NC; sh++) {
      let hits = 0;
      for (let c = 0; c < NC; c++) if (M[0][c] === M[0][(c + sh) % NC]) hits++;
      maxRho = Math.max(maxRho, hits / NC);
    }
    const rho0 = Math.log2((2 * Number(r) * Number(d)) / (Number(r) - 1)) / (2 * Math.log2(Number(p)));
    assert(maxRho <= rho0 + 1e-12);
    console.log(`PASSED Prop 2.1 [odd d]:  M^2 = r*P_{-1} - d*J & max rho(gamma)=${maxRho.toFixed(3)} <= rho_0=${rho0.toFixed(3)} on (r=61, p=13, d=3, N_C=20).`);
  }
}

// =========================================================================
// 2. PROPOSITION 2.2: MONOGENIC INDEX IDENTITY IN EXACT Z[zeta_19]
// =========================================================================
function verifyProp22MonogenicIndex() {
  const r = 19, p = 7n, d = 3, NC = 6;
  const gr = 2;
  const omega = Number(powMod(2n, 6n, 19n)); // order 3 mod 19 (7)
  const H = [1, omega, (omega * omega) % r];
  const reps = Array.from({ length: NC }, (_, i) => Number(powMod(BigInt(gr), BigInt(i), BigInt(r))));
  // Exact Z[zeta_r] arithmetic in the Z-basis {zeta^1, ..., zeta^{r-1}} (1 = -sum_{t=1}^{r-1} zeta^t)
  const mulCyc = (A, B) => {
    const tmp = new Array(r).fill(0n);
    for (let i = 1; i < r; i++) {
      if (A[i - 1] === 0n) continue;
      for (let j = 1; j < r; j++) {
        if (B[j - 1] === 0n) continue;
        tmp[(i + j) % r] += A[i - 1] * B[j - 1];
      }
    }
    const out = new Array(r - 1).fill(0n);
    for (let t = 1; t < r; t++) out[t - 1] = tmp[t] - tmp[0];
    return out;
  };
  const subCyc = (A, B) => A.map((v, i) => v - B[i]);
  const etaZ = reps.map((c) => {
    const v = new Array(r - 1).fill(0n);
    for (const h of H) v[((c * h) % r) - 1] += 1n;
    return v;
  });
  let discCyc = new Array(r - 1).fill(-1n); // +1 in Z[zeta_r]
  for (let i = 0; i < NC; i++) {
    for (let j = i + 1; j < NC; j++) {
      const diff = subCyc(etaZ[i], etaZ[j]);
      discCyc = mulCyc(discCyc, mulCyc(diff, diff));
    }
  }
  for (let t = 1; t < r - 1; t++) assert.strictEqual(discCyc[t], discCyc[0]);
  const discInt = -discCyc[0]; // exact rational integer disc(P_H), sign (-1)^{N_C/2} for odd d
  assert(discInt < 0n, `Expected negative discriminant (-1)^(6/2)=-1 for odd d=3, got ${discInt}`);
  const fieldDisc = 19n ** BigInt(NC - 1);
  const discAbs = discInt < 0n ? -discInt : discInt;
  assert.strictEqual(discAbs % fieldDisc, 0n);
  const idxSq = discAbs / fieldDisc;
  const idx = isqrt(idxSq);
  assert.strictEqual(idx * idx, idxSq);
  assert.strictEqual(idx, 77n, `Expected monogenic index 77, got ${idx}`);
  let vpIdx = 0;
  let tmpIdx = idx;
  while (tmpIdx % p === 0n) { vpIdx++; tmpIdx /= p; }
  assert.strictEqual(vpIdx, 1, `Expected v_7([O:Z[eta]]) = 1, got ${vpIdx}`);

  const { add3, pow3 } = makeFp3Cubic(p, 2n);
  const g = pow3([1n, 1n, 0n], 18n);
  assert(g[0] !== 1n || g[1] !== 0n || g[2] !== 0n, 'g must be nontrivial in mu_19');
  assert.deepStrictEqual(pow3(g, BigInt(r)), [1n, 0n, 0n], 'g must have exact order 19');
  const vals = reps.map((c) => {
    const s = H.reduce((acc, h) => add3(acc, pow3(g, BigInt((c * h) % r))), [0n, 0n, 0n]);
    assert.strictEqual(s[1], 0n, 'T_H must lie in F_7 (u coord nonzero)');
    assert.strictEqual(s[2], 0n, 'T_H must lie in F_7 (u^2 coord nonzero)');
    return s[0];
  });
  const mults = new Map();
  for (const v of vals) mults.set(v, (mults.get(v) || 0) + 1);
  let collPairs = 0;
  for (const m of mults.values()) collPairs += (m * (m - 1)) / 2;
  assert.strictEqual(collPairs, 1, `Expected exactly 1 colliding pair on (r=19, p=7, d=3), got ${collPairs}`);
  assert(vpIdx >= collPairs, `Monogenic index bound violated: v_p=${vpIdx} < ${collPairs}`);
  console.log(`PASSED Prop 2.2 [Monogenic Index]: |disc(P_H)|=${idx}^2 * 19^5 on (r=19, p=7, d=3), v_7([O:Z[eta]])=${vpIdx} >= ${collPairs} colliding pair.`);
}

// =========================================================================
// 3. PROPOSITION 2.3: VARIANCE-PARSEVAL SHARPNESS ON (r=61, d=6, N_C=10)
// =========================================================================
function verifyProp23VarianceParseval() {
  const r = 61, d = 6, NC = 10;
  const H = [1, 48, 47, 60, 13, 14];
  const Q = [];
  let q = 1;
  for (let i = 0; i < NC; i++) { Q.push(q); q = (q * 2) % r; }
  const eta = (c) => H.reduce((acc, h) => acc + Math.cos((2 * Math.PI * ((c * h) % r)) / r), 0);

  const minVar = ((r * d) / (r - 1)) * (1 - 1 / NC);
  const minAvgDiff = (2 * r * d) / (r - 1);
  const vectors = [
    { vec: [1, 0, 0, 0, 0, 0, 0, 0, 0, 0], eqExpected: true },
    { vec: [3, 4, 3, 3, 3, 3, 3, 3, 3, 3], eqExpected: true },
    { vec: [1, -1, 0, 0, 0, 0, 0, 0, 0, 0], eqExpected: false },
    { vec: [2, 0, -1, 1, 0, 3, 0, -2, 1, 0], eqExpected: false },
  ];

  for (const { vec, eqExpected } of vectors) {
    const vals = Q.map((s) => Q.reduce((acc, c, ci) => acc + vec[ci] * eta((s * c) % r), 0));
    const mean = vals.reduce((x, y) => x + y, 0) / NC;
    const empVar = vals.reduce((acc, v) => acc + (v - mean) ** 2, 0) / NC;
    const sumA = vec.reduce((x, y) => x + y, 0);
    const sumA2 = vec.reduce((x, y) => x + y * y, 0);
    const exactVar = ((r * d) / (r - 1)) * (sumA2 - (sumA * sumA) / NC);
    assert(Math.abs(empVar - exactVar) < 1e-10);
    assert(empVar >= minVar - 1e-10);
    if (eqExpected) assert(Math.abs(empVar - minVar) < 1e-10);
    else assert(empVar > minVar + 0.5);

    let sumDiff2 = 0;
    let maxShiftDiff2 = 0;
    for (let sh = 1; sh < NC; sh++) {
      let shSum = 0;
      for (let i = 0; i < NC; i++) shSum += (vals[i] - vals[(i + sh) % NC]) ** 2;
      const shMean = shSum / NC;
      if (shMean > maxShiftDiff2) maxShiftDiff2 = shMean;
      sumDiff2 += shSum;
    }
    const avgDiff2 = sumDiff2 / (NC * (NC - 1));
    assert(Math.abs(avgDiff2 - ((2 * NC) / (NC - 1)) * exactVar) < 1e-10);
    assert(maxShiftDiff2 >= avgDiff2 - 1e-10);
    if (eqExpected) {
      assert(Math.abs(avgDiff2 - minAvgDiff) < 1e-10);
      assert(Math.abs(maxShiftDiff2 - minAvgDiff) < 1e-10);
    } else {
      assert(maxShiftDiff2 > minAvgDiff + 0.5);
    }
  }
  console.log(`PASSED Prop 2.3: Variance-Parseval equality 2*N_C/(N_C-1)*Var(alpha) = 2rd/(r-1) = ${minAvgDiff.toFixed(1)} verified to <1e-10.`);
}

// =========================================================================
// 4. LEMMA 2.4: CIRCULANT GAUSS-SUM EIGENVALUES IN CHAR p AND OVER C
// =========================================================================
function verifyLemma24GaussSums() {
  // Part A (Exact Characteristic-p Finite Field Verification): r=19, p=7, d=3, N_C=6
  {
    const r = 19n, p = 7n, d = 3n, NC = 6;
    assert.strictEqual(powMod(p, 3n, r), 1n);
    assert.strictEqual((r - 1n) / d, BigInt(NC));
    const { add3, scale3, pow3 } = makeFp3Cubic(p, 2n);
    const cof = (p * p * p - 1n) / r; // 18
    let g = [1n, 0n, 0n];
    for (let t = 1n; t < 20n; t++) {
      const cand = pow3([t, 1n, 0n], cof);
      if (cand[0] !== 1n || cand[1] !== 0n || cand[2] !== 0n) { g = cand; break; }
    }
    assert(g[0] !== 1n || g[1] !== 0n || g[2] !== 0n, 'Failed to find nontrivial generator g in Lemma 2.4');
    assert.deepStrictEqual(pow3(g, r), [1n, 0n, 0n]);
    const gr = 2n;
    const omega = powMod(gr, 6n, r);
    const H = [1n, omega, (omega * omega) % r];
    const TH = (exp) => {
      let s = [0n, 0n, 0n];
      for (const h of H) s = add3(s, pow3(g, (exp * h) % r));
      assert.strictEqual(s[1], 0n);
      assert.strictEqual(s[2], 0n);
      return s[0];
    };
    const reps = Array.from({ length: NC }, (_, i) => powMod(gr, BigInt(i), r));
    const zeta6 = 3n;
    const Mtilde = Array.from({ length: NC }, (_, i) =>
      Array.from({ length: NC }, (_, j) => TH(reps[(j - i + NC) % NC]))
    );
    let prodTau = 1n;
    for (let m = 0; m < NC; m++) {
      let tau = [0n, 0n, 0n];
      for (let u = 0; u < NC; u++) {
        const chiU = powMod(zeta6, BigInt((m * u) % NC), p);
        for (const h of H) {
          tau = add3(tau, scale3(chiU, pow3(g, (reps[u] * h) % r)));
        }
      }
      assert.strictEqual(tau[1], 0n);
      assert.strictEqual(tau[2], 0n);
      assert.notStrictEqual(tau[0], 0n);
      prodTau = (prodTau * tau[0]) % p;
      for (let i = 0; i < NC; i++) {
        let lhs = 0n;
        for (let j = 0; j < NC; j++) {
          lhs = (lhs + Mtilde[i][j] * powMod(zeta6, BigInt((m * j) % NC), p)) % p;
        }
        const rhs = (tau[0] * powMod(zeta6, BigInt((m * i) % NC), p)) % p;
        assert.strictEqual(lhs, rhs);
      }
    }
    assert.notStrictEqual(prodTau, 0n);
    console.log(`PASSED Lemma 2.4 [char p=7]: Exact F_7 eigenvalues tau(chi) & det(M~)=${prodTau} != 0 verified on (r=19, p=7, d=3, N_C=6).`);
  }

  // Part B (Complex verification on r=61, d=6, N_C=10)
  const r = 61, NC = 10;
  const H = [1, 48, 47, 60, 13, 14];
  const etaC = [];
  for (let c = 0; c < NC; c++) {
    const rep = Number(powMod(2n, BigInt(c), 61n));
    let re = 0, im = 0;
    for (const h of H) {
      const ang = (2 * Math.PI * ((rep * h) % r)) / r;
      re += Math.cos(ang);
      im += Math.sin(ang);
    }
    etaC.push([re, im]);
  }
  let maxErr = 0;
  for (let kChi = 0; kChi < NC; kChi++) {
    let tRe = 0, tIm = 0;
    for (let u = 0; u < NC; u++) {
      const ang = (2 * Math.PI * kChi * u) / NC;
      tRe += etaC[u][0] * Math.cos(ang) - etaC[u][1] * Math.sin(ang);
      tIm += etaC[u][0] * Math.sin(ang) + etaC[u][1] * Math.cos(ang);
    }
    for (let a = 0; a < NC; a++) {
      let mvR = 0, mvI = 0;
      for (let b = 0; b < NC; b++) {
        const idx = (b - a + NC) % NC;
        const ang = (2 * Math.PI * kChi * b) / NC;
        mvR += etaC[idx][0] * Math.cos(ang) - etaC[idx][1] * Math.sin(ang);
        mvI += etaC[idx][0] * Math.sin(ang) + etaC[idx][1] * Math.cos(ang);
      }
      const angA = (2 * Math.PI * kChi * a) / NC;
      const rhsR = tRe * Math.cos(angA) - tIm * Math.sin(angA);
      const rhsI = tRe * Math.sin(angA) + tIm * Math.cos(angA);
      maxErr = Math.max(maxErr, Math.hypot(mvR - rhsR, mvI - rhsI));
    }
  }
  assert(maxErr < 1e-12);
  console.log(`PASSED Lemma 2.4 [complex]:  Circulant M~_{C1,C2} = T_H(g^{C2*C1^-1}) Gauss-sum eigenvalues verified (max err ${maxErr.toExponential(2)}).`);
}

// =========================================================================
// 5. EMPIRICAL MONOGENIC-INDEX SCALING AUDIT (PROPOSITION 2.2 COROLLARY)
// =========================================================================
function verifyMonogenicScalingAudit() {
  const specs = [
    { label: 'BN-like  (p=2r-1)',  r: 4177n,  d: 16n, exact2r: true },
    { label: 'BN-like  (p=2r-1)',  r: 12049n, d: 24n, exact2r: true },
    { label: 'BN-like  (p=2r-1)',  r: 30631n, d: 30n, exact2r: true },
    { label: 'BLS-like (p~r^1.5)', r: 4177n,  d: 16n, targetP: 270000n },
    { label: 'BLS-like (p~r^1.5)', r: 12049n, d: 24n, targetP: 1320000n },
    { label: 'BLS-like (p~r^1.5)', r: 30631n, d: 30n, targetP: 5360000n },
  ];
  let bnRatioMax = 0, blsZeroCount = 0;
  for (const sp of specs) {
    assert(isPrime64(sp.r) && (sp.r - 1n) % sp.d === 0n && (sp.d & 1n) === 0n);
    let p;
    if (sp.exact2r) {
      p = 2n * sp.r - 1n;
      assert(isPrime64(p), `BN-like spec r=${sp.r} must have exact prime p = 2r - 1`);
    } else {
      let m = (sp.targetP + 1n) / sp.r;
      if ((m & 1n) === 1n) m++;
      while (!isPrime64(m * sp.r - 1n)) m += 2n;
      p = m * sp.r - 1n;
    }
    const NC = Number((sp.r - 1n) / sp.d);
    let nr = 2n;
    while (powMod(nr, (p - 1n) / 2n, p) === 1n) nr++;
    const { pow2 } = makeFp2(p, nr);
    const cof = (p * p - 1n) / sp.r;
    let g = [1n, 0n];
    for (let t = 1n; t < 100n; t++) {
      const cand = pow2([t, 1n], cof);
      if (cand[0] !== 1n || cand[1] !== 0n) { g = cand; break; }
    }
    assert(g[0] !== 1n || g[1] !== 0n, `Failed to find nontrivial generator g on ${sp.label}`);
    assert.deepStrictEqual(pow2(g, sp.r), [1n, 0n], `g does not have exact order r on ${sp.label}`);
    const gr = findPrimitiveRoot(sp.r);
    const omega = powMod(gr, (sp.r - 1n) / sp.d, sp.r);
    // For even d and k=2, H pairs h with p*h = -h, so T_H(g^c) = 2 * sum_{m=0}^{d/2 - 1} Re(g^{c * omega^m})
    const halfD = Number(sp.d / 2n);
    const Hhalf = [];
    let curH = 1n;
    for (let i = 0; i < halfD; i++) { Hhalf.push(curH); curH = (curH * omega) % sp.r; }
    const mults = new Map();
    let rep = 1n;
    for (let c = 0; c < NC; c++) {
      let s0 = 0n;
      for (const h of Hhalf) {
        const pt = pow2(g, (rep * h) % sp.r);
        s0 = (s0 + pt[0]) % p;
      }
      const val = (2n * s0) % p;
      mults.set(val, (mults.get(val) || 0) + 1);
      rep = (rep * gr) % sp.r;
    }
    let collPairs = 0;
    for (const cnt of mults.values()) collPairs += (cnt * (cnt - 1)) / 2;
    const rho0 = Math.log2((2 * Number(sp.r) * Number(sp.d)) / (Number(sp.r) - 1)) / (2 * Math.log2(Number(p)));
    const amgmCeil = ((NC * (NC - 1)) / 2) * rho0;
    const relaxedL1Thresh = NC * Math.pow(Number(sp.r), 1 / 6);
    const randExp = (NC * (NC - 1)) / (2 * Number(p));
    assert(collPairs <= amgmCeil + 1e-9, `AM-GM ceiling violated on ${sp.label}`);
    assert(collPairs <= relaxedL1Thresh + 1e-9, `Relaxed L=1 threshold N_C*r^{1/6} violated on ${sp.label}`);
    if (sp.exact2r) {
      assert(randExp >= 4.0 && collPairs >= 1, `BN-like p=2r-1 group r=${sp.r} unexpectedly sparse: coll=${collPairs}, randExp=${randExp}`);
      bnRatioMax = Math.max(bnRatioMax, collPairs / randExp);
    } else if (collPairs === 0) {
      blsZeroCount++;
    }
  }
  assert(bnRatioMax <= 0.96, `Unexpected BN collision excess: ${bnRatioMax}`);
  assert.strictEqual(blsZeroCount, 3, `Expected 3/3 BLS-like p >= r^{1.5} groups strictly injective, got ${blsZeroCount}/3`);
  console.log(`PASSED Prop 2.2 [Empirical Scaling Audit]: 3 synthetic k=2 BN-like (exact p=2r-1, coll/rand <= ${bnRatioMax.toFixed(2)}x << AM-GM) vs 3 synthetic k=2 BLS-like (p~r^1.5, ${blsZeroCount}/3 strictly injective v_p=0).`);
}

module.exports = {
  verifyProp21Orthogonality,
  verifyProp22MonogenicIndex,
  verifyProp23VarianceParseval,
  verifyLemma24GaussSums,
  verifyMonogenicScalingAudit,
};
