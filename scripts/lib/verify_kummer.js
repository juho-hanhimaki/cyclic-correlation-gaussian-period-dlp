'use strict';

/**
 * Kummer sigma^2-eigenbasis tower/pure conversion (Proposition 3.3)
 * and w^1-pivot / depressed-cubic Canon_Gal (Lemma 3.9) verifications:
 *   - k=12 F_{43^12} sparse (<=14), xi_0+u (<=19), dense (<=24) dual regimes + delta^4 in F_19 branch
 *   - k=12 w^1-pivot Canon_Gal (<=23 F_p-muls + c_1=0 fallback) & 0-mul trace c_{0,0}
 *   - k=24 F_{73^24} tower (<=36 muls; xi=u 25 muls) & pure Kummer F_73[w]/(w^24-5) (20 <= 24 muls)
 *   - k=24 w^1-pivot Canon_Gal (<=53 F_p-muls + c_1=0 fallback) & k=3 depressed cubic (<=6 F_p-muls)
 */

const assert = require('assert');
const { mod, halfMod, powMod, makeFp2, makeFp3Depressed, makeWinogradDft6 } = require('./math');

const cmpPair = (a, b) => (a[0] !== b[0] ? (a[0] < b[0] ? -1 : 1) : (a[1] < b[1] ? -1 : (a[1] > b[1] ? 1 : 0)));

const cmpTowerVec = (A, B) => {
  for (let j = 0; j < A.length; j++) {
    const c = cmpPair(A[j], B[j]);
    if (c !== 0) return c;
  }
  return 0;
};

// =========================================================================
// k = 12 Kummer sigma^2-eigenbasis & Canon_Gal helpers
// =========================================================================

// Instrumented F_{p^12} = F_{p^2}[w]/(w^6 - xi) Kummer eigenbasis converter
// (p = 7 mod 12 with beta0 = -1, OR p = 1 mod 12 with small QNR beta0, e.g. BLS12-377)
// supporting all three Proposition 3.3 dual regimes:
//   'sparse'   : shift-add xi = [t<=10, 1]            => <= 14 general F_p-muls
//   'dense_x0' : non-sparse xi = [xi0, 1]             => <= 19 general F_p-muls
//   'dense'    : arbitrary dense xi = [xi0, xi1]      => <= 24 general F_p-muls
function buildKummer12(pk, xiVal, beta0 = -1n) {
  const { add2, mul2, conj2, pow2 } = makeFp2(pk, beta0);
  const g6 = pow2(xiVal, (pk * pk - 1n) / 6n);
  assert(g6[1] === 0n && powMod(g6[0], 6n, pk) === 1n && powMod(g6[0], 3n, pk) !== 1n && powMod(g6[0], 2n, pk) !== 1n);
  const gamma = g6[0];
  const delta = pow2(xiVal, (pk - 1n) / 6n);
  assert.deepStrictEqual(mul2(delta, conj2(delta)), [gamma, 0n]);
  const deltaPows = [[1n, 0n]];
  for (let j = 1; j < 6; j++) deltaPows.push(mul2(deltaPows[j - 1], delta));

  const mul12 = (A, B) => {
    const out = Array.from({ length: 6 }, () => [0n, 0n]);
    for (let i = 0; i < 6; i++) {
      for (let j = 0; j < 6; j++) {
        const prod = mul2(A[i], B[j]);
        if (i + j < 6) out[i + j] = add2(out[i + j], prod);
        else out[i + j - 6] = add2(out[i + j - 6], mul2(prod, xiVal));
      }
    }
    return out;
  };
  const frob12 = (A) => A.map((cj, j) => mul2(conj2(cj), deltaPows[j]));
  const tr12 = (A) => {
    let sum = Array.from({ length: 6 }, () => [0n, 0n]);
    let cur = A;
    for (let t = 0; t < 12; t++) {
      for (let j = 0; j < 6; j++) sum[j] = add2(sum[j], cur[j]);
      cur = frob12(cur);
    }
    assert.strictEqual(sum[0][1], 0n);
    for (let j = 1; j < 6; j++) assert.deepStrictEqual(sum[j], [0n, 0n]);
    assert.strictEqual(sum[0][0], mod(12n * A[0][0], pk));
    return sum[0][0];
  };

  const alpha = deltaPows.map((dp) => (dp[1] !== 0n ? [1n, 0n] : [1n, 1n]));
  const thetaBasis = [alpha];
  for (let t = 1; t < 12; t++) thetaBasis.push(frob12(thetaBasis[t - 1]));

  let mulCounter = 0;
  const fpMul = (x, y) => { mulCounter++; return mod(x * y, pk); };
  const dft6Winograd = makeWinogradDft6(pk, gamma, fpMul);
  const invD1 = deltaPows.map((dp) => (dp[1] !== 0n ? powMod(dp[1], pk - 2n, pk) : powMod(mod(2n * dp[0], pk), pk - 2n, pk)));
  const inv6 = powMod(6n, pk - 2n, pk);
  const kEvenDual = alpha.map((aj) => {
    const pr = mul2(aj, xiVal);
    return [mod(2n * pr[0], pk), mod(2n * beta0 * pr[1], pk)];
  });
  const kOddDual = alpha.map((aj, j) => {
    const pr = mul2(mul2(conj2(aj), deltaPows[j]), xiVal);
    return [mod(2n * pr[0], pk), mod(2n * beta0 * pr[1], pk)];
  });

  const fastTowerToNormal12Unscaled = (X) => {
    mulCounter = 0;
    const cHatEven = new Array(6), cHatOdd = new Array(6);
    for (let j = 0; j < 6; j++) {
      if (deltaPows[j][1] !== 0n) {
        const odd = fpMul(X[j][1], invD1[j]);
        const ev = mod(X[j][0] - fpMul(deltaPows[j][0], odd), pk);
        cHatEven[j] = ev; cHatOdd[j] = odd;
      } else {
        cHatEven[j] = halfMod(X[j][0] + X[j][1], pk);
        const diff = mod(X[j][0] - X[j][1], pk);
        cHatOdd[j] = j === 0 ? halfMod(diff, pk) : fpMul(diff, invD1[j]);
      }
    }
    const evOut = dft6Winograd(cHatEven, true);
    const odOut = dft6Winograd(cHatOdd, true);
    const out = new Array(12);
    for (let m = 0; m < 6; m++) { out[2 * m] = evOut[m]; out[2 * m + 1] = odOut[m]; }
    return { vec: out, muls: mulCounter };
  };

  const fastTowerToDual12Scaled = (Z, mode) => {
    mulCounter = 0;
    const vEven = new Array(6), vOdd = new Array(6);
    vEven[0] = mod(2n * (Z[0][0] + beta0 * Z[0][1]), pk);
    vOdd[0] = mod(2n * (Z[0][0] - beta0 * Z[0][1]), pk);
    for (let j = 1; j < 6; j++) {
      const zj = Z[6 - j];
      if (mode === 'sparse') {
        assert(xiVal[0] <= 10n && xiVal[1] === 1n, 'sparse mode requires shift-add xi = [t<=10, 1]');
        const zM = [mod(xiVal[0] * zj[0] + beta0 * zj[1], pk), mod(xiVal[0] * zj[1] + zj[0], pk)];
        if (deltaPows[j][1] !== 0n) {
          vEven[j] = mod(2n * zM[0], pk);
          vOdd[j] = mod(2n * (fpMul(deltaPows[j][0], zM[0]) + fpMul(mod(beta0 * deltaPows[j][1], pk), zM[1])), pk);
        } else {
          vEven[j] = mod(2n * (zM[0] + beta0 * zM[1]), pk);
          vOdd[j] = mod(2n * fpMul(deltaPows[j][0], mod(zM[0] - beta0 * zM[1], pk)), pk);
        }
      } else if (mode === 'dense_x0') {
        assert(xiVal[1] === 1n, 'dense_x0 mode requires xi = xi_0 + u');
        if (deltaPows[j][1] !== 0n) {
          vEven[j] = mod(2n * (fpMul(xiVal[0], zj[0]) + beta0 * zj[1]), pk);
        } else {
          vEven[j] = mod(2n * (fpMul(xiVal[0], mod(zj[0] + beta0 * zj[1], pk)) + beta0 * (zj[0] + zj[1])), pk);
        }
        vOdd[j] = mod(fpMul(kOddDual[j][0], zj[0]) + fpMul(kOddDual[j][1], zj[1]), pk);
      } else {
        vEven[j] = mod(fpMul(kEvenDual[j][0], zj[0]) + fpMul(kEvenDual[j][1], zj[1]), pk);
        vOdd[j] = mod(fpMul(kOddDual[j][0], zj[0]) + fpMul(kOddDual[j][1], zj[1]), pk);
      }
    }
    const evOut = dft6Winograd(vEven, false);
    const odOut = dft6Winograd(vOdd, false);
    const out = new Array(12);
    for (let m = 0; m < 6; m++) { out[2 * m] = evOut[m]; out[2 * m + 1] = odOut[m]; }
    return { vec: out, muls: mulCounter };
  };

  return {
    xi: xiVal, gamma, delta, deltaPows, alpha, thetaBasis, inv6,
    add2, conj2, mul12, frob12, tr12, fastTowerToNormal12Unscaled, fastTowerToDual12Scaled,
    fpMul, resetMuls: () => { mulCounter = 0; }, getMuls: () => mulCounter,
  };
}

// Exercise the j > 0 && delta^j in F_p diagonalized branch (BLS12-381 style xi = 1+u on p = 19 === 7 mod 12 => 13 muls)
function verifyKummer12DeltaInFpBranch() {
  const p19 = 19n, xi19 = [1n, 1n];
  const K19 = buildKummer12(p19, xi19);
  assert.strictEqual(K19.deltaPows[4][1], 0n, 'Expected delta^4 in F_19 for xi=1+u');
  const X19 = [[3n, 5n], [7n, 2n], [11n, 4n], [13n, 6n], [17n, 8n], [9n, 1n]];
  const Z19 = [[2n, 3n], [5n, 7n], [1n, 11n], [4n, 13n], [6n, 17n], [8n, 9n]];
  const rA19 = K19.fastTowerToNormal12Unscaled(X19);
  const rZ19 = K19.fastTowerToDual12Scaled(Z19, 'sparse');
  assert.strictEqual(rA19.muls, 13, `Expected 13 primal F_p-muls with delta^4 in F_p, got ${rA19.muls}`);
  assert.strictEqual(rZ19.muls, 13, `Expected 13 dual F_p-muls with delta^4 in F_p, got ${rZ19.muls}`);
  const recX19 = Array.from({ length: 6 }, () => [0n, 0n]);
  for (let u = 0; u < 12; u++) {
    const sc = mod(rA19.vec[u] * K19.inv6, p19);
    for (let j = 0; j < 6; j++) {
      recX19[j] = K19.add2(recX19[j], [mod(sc * K19.thetaBasis[u][j][0], p19), mod(sc * K19.thetaBasis[u][j][1], p19)]);
    }
  }
  assert.deepStrictEqual(recX19, X19, 'delta^4 in F_p primal normal-basis reconstruction failed');
  let cz19 = Z19;
  for (let s = 0; s < 12; s++) {
    const trExact = K19.tr12(K19.mul12(X19, cz19));
    let dSum = 0n;
    for (let u = 0; u < 12; u++) dSum = mod(dSum + rA19.vec[u] * rZ19.vec[(u - s + 12) % 12], p19);
    assert.strictEqual(dSum, trExact, `delta^4 in F_p dual trace mismatch at shift ${s}`);
    cz19 = K19.frob12(cz19);
  }
}

// Lemma 3.9 k=12 w^1-pivot exact Canon_Gal (including c_1=0 fallback & instrumented <=23 F_p-muls) & 0-mul trace c_{0,0}
function verifyCanonGal12(pk, Ksparse, A12) {
  const { gamma, delta, deltaPows, conj2, frob12, fpMul, resetMuls, getMuls } = Ksparse;
  const gammaPows = [1n];
  for (let m = 1; m < 6; m++) gammaPows.push(mod(gammaPows[m - 1] * gamma, pk));
  const fp2MulCounted = (x, y) => {
    const v0 = fpMul(x[0], y[0]);
    const v1 = fpMul(x[1], y[1]);
    const v2 = fpMul(mod(x[0] + x[1], pk), mod(y[0] + y[1], pk));
    return [mod(v0 - v1, pk), mod(v2 - v0 - v1, pk)];
  };
  const applyFrobPowFast = (X, t, precomputedW1 = null) => {
    const isOdd = (t & 1) === 1;
    const m = t >> 1;
    return X.map((cj, j) => {
      const base = isOdd ? conj2(cj) : cj;
      if (j === 0) return base;
      if (j === 1 && precomputedW1 !== null) return precomputedW1;
      const gPow = gammaPows[(m * j) % 6];
      if (!isOdd) {
        if (gPow === 1n) return base;
        if (gPow === pk - 1n) return [mod(-base[0], pk), mod(-base[1], pk)];
        return [fpMul(base[0], gPow), fpMul(base[1], gPow)];
      }
      const coeff = [mod(deltaPows[j][0] * gPow, pk), mod(deltaPows[j][1] * gPow, pk)];
      return fp2MulCounted(base, coeff);
    });
  };
  const w1PivotCanon = (X) => {
    if (X[1][0] === 0n && X[1][1] === 0n) {
      let best = X, cur = X;
      for (let t = 1; t < 12; t++) {
        cur = frob12(cur);
        if (cmpTowerVec(cur, best) < 0) best = cur;
      }
      return { rep: best, muls: -1 };
    }
    resetMuls();
    const c1 = X[1];
    const c1Odd = fp2MulCounted(conj2(c1), delta); // 3 muls
    const evHalf = [c1, [fpMul(c1[0], gammaPows[1]), fpMul(c1[1], gammaPows[1])], [fpMul(c1[0], gammaPows[2]), fpMul(c1[1], gammaPows[2])]]; // 4 muls
    const odHalf = [c1Odd, [fpMul(c1Odd[0], gammaPows[1]), fpMul(c1Odd[1], gammaPows[1])], [fpMul(c1Odd[0], gammaPows[2]), fpMul(c1Odd[1], gammaPows[2])]]; // 4 muls
    let bestT = 0, bestW1 = c1;
    for (let m = 0; m < 6; m++) {
      const ev = m < 3 ? evHalf[m] : [mod(-evHalf[m - 3][0], pk), mod(-evHalf[m - 3][1], pk)];
      if (cmpPair(ev, bestW1) < 0) { bestW1 = ev; bestT = 2 * m; }
      const od = m < 3 ? odHalf[m] : [mod(-odHalf[m - 3][0], pk), mod(-odHalf[m - 3][1], pk)];
      if (cmpPair(od, bestW1) < 0) { bestW1 = od; bestT = 2 * m + 1; }
    }
    const rep = applyFrobPowFast(X, bestT, bestW1);
    return { rep, muls: getMuls() };
  };

  const refCanon = w1PivotCanon(A12).rep;
  const refC00 = A12[0][0];
  const orbA12 = [];
  let conjA = A12, maxCanonMuls = 0;
  for (let t = 0; t < 12; t++) {
    orbA12.push(conjA);
    assert.deepStrictEqual(applyFrobPowFast(A12, t), conjA, `applyFrobPowFast mismatch at t=${t}`);
    const cObj = w1PivotCanon(conjA);
    assert.deepStrictEqual(cObj.rep, refCanon);
    assert(cObj.muls <= 23, `w^1-pivot Canon_Gal exceeded 23 F_p-muls: ${cObj.muls}`);
    if (cObj.muls > maxCanonMuls) maxCanonMuls = cObj.muls;
    assert.strictEqual(conjA[0][0], refC00);
    conjA = frob12(conjA);
  }
  assert.strictEqual(new Set(orbA12.map((x) => x[1].join(','))).size, 12, 'k=12 non-zero w^1-coordinates must be pairwise distinct across all 12 conjugates');
  assert.deepStrictEqual(refCanon, orbA12.reduce((a, b) => (cmpPair(a[1], b[1]) <= 0 ? a : b)), 'k=12 w^1-pivot Canon_Gal did not match exact orbit minimum');

  const A12ZeroC1 = [[3n, 7n], [0n, 0n], [19n, 2n], [23n, 31n], [17n, 13n], [29n, 41n]];
  const zObj0 = w1PivotCanon(A12ZeroC1);
  assert.strictEqual(zObj0.muls, -1, 'k=12 c_1=0 must trigger fallback');
  let conjZero = A12ZeroC1;
  for (let t = 0; t < 12; t++) {
    const zObj = w1PivotCanon(conjZero);
    assert.strictEqual(zObj.muls, -1, 'k=12 c_1=0 conjugate must trigger fallback');
    assert.deepStrictEqual(zObj.rep, zObj0.rep);
    conjZero = frob12(conjZero);
  }
  return maxCanonMuls;
}

function verifyKummer12AndCanonGal() {
  const pk = 43n; // p = 7 mod 12 => F_{p^2} = F_p[u]/(u^2+1), F_{p^12} = F_{p^2}[w]/(w^6 - xi)
  const { add2, pow2 } = makeFp2(pk, -1n);
  const isGoodXi6 = (cand) => {
    const g6 = pow2(cand, (pk * pk - 1n) / 6n);
    return g6[1] === 0n && powMod(g6[0], 6n, pk) === 1n && powMod(g6[0], 3n, pk) !== 1n && powMod(g6[0], 2n, pk) !== 1n;
  };
  let xiSparse = null, xiDenseX0 = null, xiDenseFull = null;
  for (let t = 1n; t <= 10n; t++) if (isGoodXi6([t, 1n])) { xiSparse = [t, 1n]; break; }
  for (let t = 11n; t < pk; t++) if (isGoodXi6([t, 1n])) { xiDenseX0 = [t, 1n]; break; }
  for (let t0 = 11n; t0 < pk && !xiDenseFull; t0++) {
    for (let t1 = 7n; t1 < pk; t1++) {
      if (isGoodXi6([t0, t1])) { xiDenseFull = [t0, t1]; break; }
    }
  }
  assert(xiSparse && xiDenseX0 && xiDenseFull, 'Failed to locate sparse, dense-xi0, and full-dense xi over F_{43^2}');

  const A12 = [[3n, 7n], [11n, 5n], [19n, 2n], [23n, 31n], [17n, 13n], [29n, 41n]];
  const Z12 = [[4n, 9n], [12n, 6n], [21n, 8n], [33n, 14n], [27n, 25n], [15n, 37n]];

  const verifyDualRegime = (xiVal, mode, maxDualMuls) => {
    const K = buildKummer12(pk, xiVal);
    const rA = K.fastTowerToNormal12Unscaled(A12);
    const rZ = K.fastTowerToDual12Scaled(Z12, mode);
    assert(rA.muls <= 14, `Expected <= 14 primal F_p-muls (mode=${mode}), got ${rA.muls}`);
    assert(rZ.muls <= maxDualMuls, `Expected <= ${maxDualMuls} dual F_p-muls (mode=${mode}), got ${rZ.muls}`);
    const aNorm = rA.vec.map((v) => mod(v * K.inv6, pk));
    const reconA = Array.from({ length: 6 }, () => [0n, 0n]);
    for (let u = 0; u < 12; u++) {
      for (let j = 0; j < 6; j++) {
        reconA[j] = add2(reconA[j], [mod(aNorm[u] * K.thetaBasis[u][j][0], pk), mod(aNorm[u] * K.thetaBasis[u][j][1], pk)]);
      }
    }
    assert.deepStrictEqual(reconA, A12);
    let curZ = Z12;
    for (let s = 0; s < 12; s++) {
      const exactTr = K.tr12(K.mul12(A12, curZ));
      let dualSum = 0n;
      for (let u = 0; u < 12; u++) dualSum = mod(dualSum + rA.vec[u] * rZ.vec[(u - s + 12) % 12], pk);
      assert.strictEqual(dualSum, exactTr, `k=12 trace-duality mismatch (mode=${mode}, shift=${s})`);
      curZ = K.frob12(curZ);
    }
    return { K, rA, rZ };
  };

  const { K: Ksparse, rA: resA, rZ: resZ } = verifyDualRegime(xiSparse, 'sparse', 14);
  const { rZ: resZDenseX0 } = verifyDualRegime(xiDenseX0, 'dense_x0', 19);
  const { rZ: resZDenseFull } = verifyDualRegime(xiDenseFull, 'dense', 24);
  verifyKummer12DeltaInFpBranch();
  const maxCanonMuls = verifyCanonGal12(pk, Ksparse, A12);

  // Proposition 3.3 p === 1 (mod 12) branch (BLS12-377 style: p=37, beta_0=2 QNR, u^2=2, <= 14 F_p-muls)
  {
    const p37 = 37n, beta37 = 2n;
    assert.strictEqual(p37 % 12n, 1n);
    assert.strictEqual(powMod(beta37, (p37 - 1n) / 2n, p37), p37 - 1n);
    const { pow2: pow2_37 } = makeFp2(p37, beta37);
    let xi37 = null;
    for (let t = 1n; t <= 10n; t++) {
      const g6 = pow2_37([t, 1n], (p37 * p37 - 1n) / 6n);
      if (g6[1] === 0n && powMod(g6[0], 6n, p37) === 1n && powMod(g6[0], 3n, p37) !== 1n && powMod(g6[0], 2n, p37) !== 1n) {
        xi37 = [t, 1n]; break;
      }
    }
    assert(xi37 !== null, 'Failed to find sparse sextic non-residue over F_{37^2}');
    const K37 = buildKummer12(p37, xi37, beta37);
    const X37 = [[2n, 5n], [7n, 11n], [13n, 3n], [17n, 19n], [23n, 29n], [31n, 1n]];
    const Z37 = [[3n, 8n], [9n, 12n], [14n, 4n], [20n, 21n], [25n, 30n], [33n, 6n]];
    const rA37 = K37.fastTowerToNormal12Unscaled(X37);
    const rZ37 = K37.fastTowerToDual12Scaled(Z37, 'sparse');
    assert(rA37.muls <= 14 && rZ37.muls <= 14, `p=1 mod 12 Kummer exceeded 14 muls: ${rA37.muls}/${rZ37.muls}`);
    let cz37 = Z37;
    for (let s = 0; s < 12; s++) {
      const exactTr = K37.tr12(K37.mul12(X37, cz37));
      let dSum = 0n;
      for (let u = 0; u < 12; u++) dSum = mod(dSum + rA37.vec[u] * rZ37.vec[(u - s + 12) % 12], p37);
      assert.strictEqual(dSum, exactTr, `p=1 mod 12 dual trace mismatch at shift ${s}`);
      cz37 = K37.frob12(cz37);
    }
  }

  console.log(
    `PASSED Prop 3.3 & Lemma 3.9 [Sharpened Kummer F_{43^12} & p=1(mod 12) F_{37^12}]: ${resA.muls} primal / ${resZ.muls} sparse (${resZDenseX0.muls}<=19 xi0+u, ${resZDenseFull.muls}<=24 dense xi) dual F_p-muls, ` +
    `exact 12-shift trace-duality, w^1-pivot Canon_Gal (max ${maxCanonMuls} <= 23 muls + 12/12 distinct w^1 + c1=0 fallback) & 0-mul trace c_{0,0}.`
  );
}

// =========================================================================
// k = 24 Kummer tower/pure conversion, k=24 Canon_Gal, & k=3 Canon_Gal
// =========================================================================

function makeGoodThomasDft12(p24, gam12, fpMul) {
  const i4 = powMod(gam12, 3n, p24); // order 4 in F_p
  const w3 = powMod(gam12, 4n, p24); // order 3 in F_p
  const cW3 = halfMod(w3 - mod(w3 * w3, p24), p24);
  const dft4 = (v, inv) => {
    const s0 = mod(v[0] + v[2], p24), d0 = mod(v[0] - v[2], p24);
    const s1 = mod(v[1] + v[3], p24), d1 = mod(v[1] - v[3], p24);
    const jd1 = fpMul(inv ? mod(-i4, p24) : i4, d1);
    return [mod(s0 + s1, p24), mod(d0 + jd1, p24), mod(s0 - s1, p24), mod(d0 - jd1, p24)];
  };
  const dft3 = (v, inv) => {
    const s = mod(v[1] + v[2], p24), df = mod(v[1] - v[2], p24);
    const t = mod(v[0] - halfMod(s, p24), p24);
    const m = fpMul(inv ? mod(-cW3, p24) : cW3, df);
    return [mod(v[0] + s, p24), mod(t + m, p24), mod(t - m, p24)];
  };
  return (arr, inv) => {
    const mid = Array.from({ length: 4 }, () => new Array(3));
    for (let b = 0; b < 3; b++) {
      const col = [0, 1, 2, 3].map((a) => arr[(3 * a + 4 * b) % 12]);
      const f = dft4(col, inv);
      for (let c = 0; c < 4; c++) mid[c][b] = f[c];
    }
    const out = new Array(12);
    for (let c = 0; c < 4; c++) {
      const f = dft3(mid[c], inv);
      for (let d = 0; d < 3; d++) out[(9 * c + 4 * d) % 12] = f[d];
    }
    return out;
  };
}

function verifyKummer24Tower(p24, beta0, xi24, X24, Z24, { maxMuls = 36, exactMuls = null } = {}) {
  const { add2, mul2, conj2, pow2 } = makeFp2(p24, beta0);
  let mulCount24 = 0;
  const fpM24 = (a, b) => { mulCount24++; return mod(a * b, p24); };

  const r2 = pow2(xi24, (p24 * p24 - 1n) / 2n);
  const r3 = pow2(xi24, (p24 * p24 - 1n) / 3n);
  assert(!(r2[0] === 1n && r2[1] === 0n) && !(r3[0] === 1n && r3[1] === 0n), 'xi must be a 12th non-residue in F_{p^2}');
  assert(xi24[0] <= 16n && xi24[1] === 1n, 'expected shift-add sparse xi = [x0<=16, 1]');

  const delta24 = pow2(xi24, (p24 - 1n) / 12n);
  const gamma24 = mul2(delta24, conj2(delta24))[0];
  assert(powMod(gamma24, 12n, p24) === 1n && powMod(gamma24, 6n, p24) !== 1n && powMod(gamma24, 4n, p24) !== 1n);
  const dp24 = [[1n, 0n]];
  for (let j = 1; j < 12; j++) dp24.push(mul2(dp24[j - 1], delta24));

  const mul24 = (A, B) => {
    const out = Array.from({ length: 12 }, () => [0n, 0n]);
    for (let i = 0; i < 12; i++) for (let j = 0; j < 12; j++) {
      const pr = mul2(A[i], B[j]);
      out[(i + j) % 12] = add2(out[(i + j) % 12], i + j < 12 ? pr : mul2(pr, xi24));
    }
    return out;
  };
  const frob24 = (A) => A.map((c, j) => mul2(conj2(c), dp24[j]));
  const dft12 = makeGoodThomasDft12(p24, gamma24, fpM24);
  const invD1_24 = dp24.map((dp) => (dp[1] !== 0n ? powMod(dp[1], p24 - 2n, p24) : powMod(mod(2n * dp[0], p24), p24 - 2n, p24)));

  mulCount24 = 0;
  const ce = new Array(12), co = new Array(12);
  for (let j = 0; j < 12; j++) {
    if (dp24[j][1] !== 0n) {
      const od = fpM24(X24[j][1], invD1_24[j]);
      ce[j] = mod(X24[j][0] - fpM24(dp24[j][0], od), p24);
      co[j] = od;
    } else {
      ce[j] = halfMod(X24[j][0] + X24[j][1], p24);
      const df = mod(X24[j][0] - X24[j][1], p24);
      co[j] = j === 0 ? halfMod(df, p24) : fpM24(df, invD1_24[j]);
    }
  }
  const E = dft12(ce, true), O = dft12(co, true);
  const a24 = Array.from({ length: 24 }, (_, idx) => (idx % 2 === 0 ? E[idx >> 1] : O[idx >> 1]));
  const primalMulCount24 = mulCount24;
  assert(primalMulCount24 <= maxMuls, `k=24 Kummer took ${primalMulCount24} > ${maxMuls} muls`);
  if (exactMuls !== null) assert.strictEqual(primalMulCount24, exactMuls, `k=24 Kummer primal expected ${exactMuls} muls, got ${primalMulCount24}`);

  const theta24 = dp24.map((dp) => (dp[1] !== 0n ? [1n, 0n] : [1n, 1n]));
  const thetaOrbs24 = [theta24];
  for (let u = 1; u < 24; u++) thetaOrbs24.push(frob24(thetaOrbs24[u - 1]));
  const inv12_24 = powMod(12n, p24 - 2n, p24);
  const recX24 = Array.from({ length: 12 }, () => [0n, 0n]);
  for (let u = 0; u < 24; u++) {
    const sc = mod(a24[u] * inv12_24, p24);
    for (let j = 0; j < 12; j++) recX24[j] = add2(recX24[j], [mod(sc * thetaOrbs24[u][j][0], p24), mod(sc * thetaOrbs24[u][j][1], p24)]);
  }
  assert.deepStrictEqual(recX24, X24, 'k=24 Kummer normal-basis reconstruction failed');

  const mulXi24Sparse = (z) => [mod(xi24[0] * z[0] + beta0 * z[1], p24), mod(z[0] + xi24[0] * z[1], p24)];
  const dualOddCoeff24 = dp24.map((dp) => {
    const aConj = dp[1] !== 0n ? [1n, 0n] : [1n, mod(-1n, p24)];
    const ad = mul2(aConj, dp);
    return [mod(2n * ad[0], p24), mod(2n * beta0 * ad[1], p24)];
  });
  mulCount24 = 0;
  const de = new Array(12), do_ = new Array(12);
  de[0] = mod(2n * (Z24[0][0] + beta0 * Z24[0][1]), p24);
  do_[0] = mod(2n * (Z24[0][0] - beta0 * Z24[0][1]), p24);
  for (let j = 1; j < 12; j++) {
    const Y = mulXi24Sparse(Z24[12 - j]);
    if (dp24[j][1] !== 0n) {
      de[j] = mod(2n * Y[0], p24);
      do_[j] = mod(fpM24(dualOddCoeff24[j][0], Y[0]) + fpM24(dualOddCoeff24[j][1], Y[1]), p24);
    } else {
      de[j] = mod(2n * (Y[0] + beta0 * Y[1]), p24);
      do_[j] = fpM24(dualOddCoeff24[j][0], mod(Y[0] - beta0 * Y[1], p24));
    }
  }
  const dE = dft12(de, false), dO = dft12(do_, false);
  const b24Fast = Array.from({ length: 24 }, (_, idx) => (idx % 2 === 0 ? dE[idx >> 1] : dO[idx >> 1]));
  const dualMulCount24 = mulCount24;
  assert(dualMulCount24 <= maxMuls, `k=24 Kummer dual took ${dualMulCount24} > ${maxMuls} muls`);
  if (exactMuls !== null) assert.strictEqual(dualMulCount24, exactMuls, `k=24 Kummer dual expected ${exactMuls} muls, got ${dualMulCount24}`);
  const b24 = Array.from({ length: 24 }, (_, v) => mod(2n * mul24(thetaOrbs24[v], Z24)[0][0], p24));
  assert.deepStrictEqual(b24Fast, b24, 'k=24 Kummer fast O(k) dual conversion mismatch vs brute-force trace');

  let curZ24 = Z24;
  for (let s = 0; s < 24; s++) {
    const trExact = mod(24n * mul24(X24, curZ24)[0][0], p24);
    let dot = 0n;
    for (let u = 0; u < 24; u++) dot = mod(dot + a24[u] * b24Fast[(u - s + 24) % 24], p24);
    assert.strictEqual(dot, trExact, `k=24 Kummer trace-duality mismatch at shift ${s}`);
    curZ24 = frob24(curZ24);
  }
  return { gamma24, dp24, frob24, primalMulCount24, dualMulCount24 };
}

// Proposition 3.3: Pure Kummer k=24 basis F_73[w]/(w^24 - 5) with Good-Thomas 8x3 DFT (20 <= 24 general F_p-muls)
function verifyKummer24Pure(p24, betaPure) {
  assert(powMod(betaPure, (p24 - 1n) / 2n, p24) !== 1n && powMod(betaPure, (p24 - 1n) / 3n, p24) !== 1n);
  const gamPure24 = powMod(betaPure, (p24 - 1n) / 24n, p24);
  assert(powMod(gamPure24, 24n, p24) === 1n && powMod(gamPure24, 12n, p24) === p24 - 1n && powMod(gamPure24, 8n, p24) !== 1n);
  const w8 = powMod(gamPure24, 3n, p24);
  const w8Inv = powMod(w8, 7n, p24);
  const i4P8 = powMod(w8, 2n, p24);
  const w3P8 = powMod(gamPure24, 8n, p24);
  const cW3P8 = halfMod(w3P8 - mod(w3P8 * w3P8, p24), p24);
  const c8PlusFwd = halfMod(w8 + powMod(w8, 3n, p24), p24);
  const c8MinusFwd = halfMod(w8 - powMod(w8, 3n, p24), p24);
  const c8PlusInv = halfMod(w8Inv + powMod(w8Inv, 3n, p24), p24);
  const c8MinusInv = halfMod(w8Inv - powMod(w8Inv, 3n, p24), p24);

  let mulCount = 0;
  const fpMul = (a, b) => { mulCount++; return mod(a * b, p24); };
  const dft8Winograd = (x, inv) => {
    const u0 = mod(x[0] + x[4], p24), u1 = mod(x[1] + x[5], p24), u2 = mod(x[2] + x[6], p24), u3 = mod(x[3] + x[7], p24);
    const v0 = mod(x[0] - x[4], p24), v1 = mod(x[1] - x[5], p24), v2 = mod(x[2] - x[6], p24), v3 = mod(x[3] - x[7], p24);
    const iUse = inv ? mod(-i4P8, p24) : i4P8;
    const s02 = mod(u0 + u2, p24), d02 = mod(u0 - u2, p24);
    const s13 = mod(u1 + u3, p24), d13 = mod(u1 - u3, p24);
    const tEv = fpMul(iUse, d13);
    const Y0 = mod(s02 + s13, p24), Y4 = mod(s02 - s13, p24);
    const Y2 = mod(d02 + tEv, p24), Y6 = mod(d02 - tEv, p24);
    const iv2 = fpMul(iUse, v2);
    const p0 = mod(v0 + iv2, p24), m0 = mod(v0 - iv2, p24);
    const sOdd = fpMul(inv ? c8PlusInv : c8PlusFwd, mod(v1 + v3, p24));
    const dOdd = fpMul(inv ? c8MinusInv : c8MinusFwd, mod(v1 - v3, p24));
    const A = mod(sOdd + dOdd, p24), B = mod(sOdd - dOdd, p24);
    return [Y0, mod(p0 + A, p24), Y2, mod(m0 + B, p24), Y4, mod(p0 - A, p24), Y6, mod(m0 - B, p24)];
  };
  const dft3Pure = (v, inv) => {
    const s = mod(v[1] + v[2], p24), df = mod(v[1] - v[2], p24);
    const t = mod(v[0] - halfMod(s, p24), p24);
    const m = fpMul(inv ? mod(-cW3P8, p24) : cW3P8, df);
    return [mod(v[0] + s, p24), mod(t + m, p24), mod(t - m, p24)];
  };
  const dft24GT = (arr, inv) => {
    const mid = Array.from({ length: 8 }, () => new Array(3));
    for (let b = 0; b < 3; b++) {
      const col = [0, 1, 2, 3, 4, 5, 6, 7].map((a) => arr[(3 * a + 8 * b) % 24]);
      const f = dft8Winograd(col, inv);
      for (let c = 0; c < 8; c++) mid[c][b] = f[c];
    }
    const out = new Array(24);
    for (let c = 0; c < 8; c++) {
      const f = dft3Pure(mid[c], inv);
      for (let d = 0; d < 3; d++) out[(9 * c + 16 * d) % 24] = f[d];
    }
    return out;
  };
  const mulPure24 = (A, B) => {
    const out = new Array(24).fill(0n);
    for (let i = 0; i < 24; i++) for (let j = 0; j < 24; j++) {
      const pr = mod(A[i] * B[j], p24);
      out[(i + j) % 24] = mod(out[(i + j) % 24] + (i + j < 24 ? pr : betaPure * pr), p24);
    }
    return out;
  };
  const frobPure24 = (A) => A.map((c, j) => mod(c * powMod(gamPure24, BigInt(j), p24), p24));

  const XP24 = Array.from({ length: 24 }, (_, j) => BigInt((j * 13 + 7) % 73));
  const ZP24 = Array.from({ length: 24 }, (_, j) => BigInt((j * 19 + 11) % 73));
  mulCount = 0;
  const aPure24 = dft24GT(XP24, true);
  const pureK24PrimalMuls = mulCount;
  assert(pureK24PrimalMuls <= 24, `Pure Kummer k=24 primal took ${pureK24PrimalMuls} > 24 muls`);

  const inv24_73 = powMod(24n, p24 - 2n, p24);
  const recXP24 = new Array(24).fill(0n);
  for (let j = 0; j < 24; j++) {
    let s = 0n;
    for (let u = 0; u < 24; u++) s = mod(s + aPure24[u] * powMod(gamPure24, BigInt((u * j) % 24), p24), p24);
    recXP24[j] = mod(s * inv24_73, p24);
  }
  assert.deepStrictEqual(recXP24, XP24, 'Pure Kummer k=24 primal reconstruction failed');

  mulCount = 0;
  const zShift = [ZP24[0]];
  for (let j = 1; j < 24; j++) zShift.push(mod(betaPure * ZP24[24 - j], p24));
  const bPure24 = dft24GT(zShift, false);
  const pureK24DualMuls = mulCount;
  assert(pureK24DualMuls <= 24, `Pure Kummer k=24 dual took ${pureK24DualMuls} > 24 muls`);

  let curZP24 = ZP24;
  for (let s = 0; s < 24; s++) {
    const trExact = mod(24n * mulPure24(XP24, curZP24)[0], p24);
    let dot = 0n;
    for (let u = 0; u < 24; u++) dot = mod(dot + aPure24[u] * bPure24[(u - s + 24) % 24], p24);
    assert.strictEqual(dot, trExact, `Pure Kummer k=24 trace-duality mismatch at shift ${s}`);
    curZP24 = frobPure24(curZP24);
  }
  return { pureK24PrimalMuls, pureK24DualMuls };
}

// Lemma 3.9: instrumented k=24 w^1-pivot Canon_Gal (<= 53 F_p-muls general, <= 42 when delta in F_p, + c_1 = 0 fallback)
function verifyCanonGal24(p24, beta0, towerCtx, X24, maxMuls = 53) {
  const { gamma24, dp24, frob24 } = towerCtx;
  const { conj2 } = makeFp2(p24, beta0);
  const g24Pows = [1n];
  for (let t = 1; t < 12; t++) g24Pows.push(mod(g24Pows[t - 1] * gamma24, p24));
  assert.strictEqual(g24Pows[6], p24 - 1n, 'gamma24^6 must equal -1 mod p24');

  let m24Can = 0;
  const fpM24Can = (a, b) => { m24Can++; return mod(a * b, p24); };
  const mul2Kar24 = (x, y) => {
    const m0 = fpM24Can(x[0], y[0]), m1 = fpM24Can(x[1], y[1]);
    const m2 = fpM24Can(mod(x[0] + x[1], p24), mod(y[0] + y[1], p24));
    return [mod(m0 + beta0 * m1, p24), mod(m2 - m0 - m1, p24)];
  };
  const canonGal24 = (X) => {
    m24Can = 0;
    const c1 = X[1];
    if (c1[0] === 0n && c1[1] === 0n) {
      let best = X, cur = X;
      for (let t = 1; t < 24; t++) { cur = frob24(cur); if (cmpTowerVec(cur, best) < 0) best = cur; }
      return { best, isOdd: false, fallback: true };
    }
    let bestPair = c1, bestT = 0;
    const negC1 = [mod(-c1[0], p24), mod(-c1[1], p24)];
    if (cmpPair(negC1, bestPair) < 0) { bestPair = negC1; bestT = 12; }
    for (let m = 1; m < 6; m++) {
      const gm = g24Pows[m];
      const ev = [fpM24Can(c1[0], gm), fpM24Can(c1[1], gm)];
      if (cmpPair(ev, bestPair) < 0) { bestPair = ev; bestT = 2 * m; }
      const evN = [mod(-ev[0], p24), mod(-ev[1], p24)];
      if (cmpPair(evN, bestPair) < 0) { bestPair = evN; bestT = 2 * (m + 6); }
    }
    const c1Conj = conj2(c1);
    const c1Odd = dp24[1][1] === 0n
      ? [fpM24Can(c1Conj[0], dp24[1][0]), fpM24Can(c1Conj[1], dp24[1][0])]
      : mul2Kar24(c1Conj, dp24[1]);
    if (cmpPair(c1Odd, bestPair) < 0) { bestPair = c1Odd; bestT = 1; }
    const negOdd = [mod(-c1Odd[0], p24), mod(-c1Odd[1], p24)];
    if (cmpPair(negOdd, bestPair) < 0) { bestPair = negOdd; bestT = 13; }
    for (let m = 1; m < 6; m++) {
      const gm = g24Pows[m];
      const od = [fpM24Can(c1Odd[0], gm), fpM24Can(c1Odd[1], gm)];
      if (cmpPair(od, bestPair) < 0) { bestPair = od; bestT = 2 * m + 1; }
      const odN = [mod(-od[0], p24), mod(-od[1], p24)];
      if (cmpPair(odN, bestPair) < 0) { bestPair = odN; bestT = 2 * (m + 6) + 1; }
    }
    const out = new Array(12), isOdd = (bestT & 1) === 1, mHalf = bestT >> 1;
    out[0] = isOdd ? conj2(X[0]) : X[0];
    out[1] = bestPair;
    for (let j = 2; j < 12; j++) {
      const gPow = g24Pows[(j * mHalf) % 12];
      if (!isOdd) {
        if (gPow === 1n) out[j] = X[j];
        else if (gPow === p24 - 1n) out[j] = [mod(-X[j][0], p24), mod(-X[j][1], p24)];
        else out[j] = [fpM24Can(X[j][0], gPow), fpM24Can(X[j][1], gPow)];
      } else {
        const dScaled = [mod(dp24[j][0] * gPow, p24), mod(dp24[j][1] * gPow, p24)];
        const cj = conj2(X[j]);
        out[j] = dScaled[1] === 0n ? [fpM24Can(cj[0], dScaled[0]), fpM24Can(cj[1], dScaled[0])] : mul2Kar24(cj, dScaled);
      }
    }
    return { best: out, isOdd, fallback: false };
  };

  const c24Base = canonGal24(X24);
  assert(!c24Base.fallback && m24Can <= maxMuls, `k=24 w^1-pivot Canon_Gal took ${m24Can} > ${maxMuls} muls`);
  let maxM24Can = m24Can, curX24Orb = X24, sawOdd = false;
  const orbX24 = [];
  for (let t = 0; t < 24; t++) {
    orbX24.push(curX24Orb);
    const ct = canonGal24(curX24Orb);
    if (ct.isOdd) sawOdd = true;
    assert(!ct.fallback && m24Can <= maxMuls, `k=24 Canon_Gal orbit step ${t} took ${m24Can} > ${maxMuls} muls`);
    if (m24Can > maxM24Can) maxM24Can = m24Can;
    assert.deepStrictEqual(ct.best, c24Base.best, `k=24 Canon_Gal not Frobenius-invariant at step ${t}`);
    curX24Orb = frob24(curX24Orb);
  }
  assert(sawOdd, 'k=24 Canon_Gal test must exercise odd-step branch');
  assert.strictEqual(new Set(orbX24.map((x) => x[1].join(','))).size, 24, 'k=24 non-zero w^1-coordinates must be pairwise distinct across all 24 conjugates');
  assert.deepStrictEqual(c24Base.best, orbX24.reduce((a, b) => (cmpPair(a[1], b[1]) <= 0 ? a : b)), 'k=24 Canon_Gal did not match exact orbit minimum');

  const X24ZeroC1 = X24.map((c, j) => (j === 1 ? [0n, 0n] : c));
  const fb24 = canonGal24(X24ZeroC1);
  assert(fb24.fallback, 'k=24 Canon_Gal should trigger fallback on c_1 = 0');
  assert.deepStrictEqual(canonGal24(frob24(X24ZeroC1)).best, fb24.best, 'k=24 c_1=0 fallback not Frobenius-invariant');
  return maxM24Can;
}

// Lemma 3.9: k=3 depressed-cubic <=6-mul Canon_Gal (F_{p^3} = F_p[u]/(u^3 + 2u + 6), p = 101)
function verifyCanonGal3() {
  const p3 = 101n, a1_3 = 2n, a0_3 = 6n;
  for (let rt = 0n; rt < p3; rt++) assert.notStrictEqual(mod(rt ** 3n + a1_3 * rt + a0_3, p3), 0n, 'cubic not irreducible');
  const { mul3: mul3c, pow3: pow3c } = makeFp3Depressed(p3, a1_3, a0_3);
  const uP = pow3c([0n, 1n, 0n], p3);
  const u2P = mul3c(uP, uP);
  let m3 = 0;
  const fpM3 = (a, b) => { m3++; return mod(a * b, p3); };
  const canon3 = (x) => {
    m3 = 0;
    const s1 = [
      mod(x[0] + fpM3(x[1], uP[0]) + fpM3(x[2], u2P[0]), p3),
      mod(fpM3(x[1], uP[1]) + fpM3(x[2], u2P[1]), p3),
      mod(fpM3(x[1], uP[2]) + fpM3(x[2], u2P[2]), p3),
    ];
    // For depressed cubic u^3 + a1*u + a0: Tr(1)=3, Tr(u)=0, Tr(u^2)=-2*a1
    const trX = mod(3n * x[0] - 2n * a1_3 * x[2], p3);
    const s2 = [mod(trX - x[0] - s1[0], p3), mod(-x[1] - s1[1], p3), mod(-x[2] - s1[2], p3)];
    assert.deepStrictEqual(s1, pow3c(x, p3));
    assert.deepStrictEqual(s2, pow3c(s1, p3));
    const cands = [x, s1, s2];
    cands.sort((A, B) => (A[0] !== B[0] ? (A[0] < B[0] ? -1 : 1) : (A[1] !== B[1] ? (A[1] < B[1] ? -1 : 1) : (A[2] < B[2] ? -1 : (A[2] > B[2] ? 1 : 0)))));
    return cands[0];
  };
  const sample3 = [17n, 43n, 89n];
  const c0 = canon3(sample3);
  assert(m3 <= 6, `k=3 Canon_Gal took ${m3} > 6 muls`);
  assert.deepStrictEqual(canon3(pow3c(sample3, p3)), c0);
  assert.deepStrictEqual(canon3(pow3c(sample3, p3 * p3)), c0);
  return m3;
}

function verifyKummer24AndCanonGal3() {
  const p24 = 73n, beta0 = 5n; // p = 1 mod 24, 5^36 = -1 mod 73 (QNR)
  assert.strictEqual(powMod(beta0, (p24 - 1n) / 2n, p24), p24 - 1n);
  const { pow2 } = makeFp2(p24, beta0);
  let xi24 = null;
  for (let x0 = 1n; x0 < p24; x0++) {
    const cand = [x0, 1n];
    const r2 = pow2(cand, (p24 * p24 - 1n) / 2n);
    const r3 = pow2(cand, (p24 * p24 - 1n) / 3n);
    if (!(r2[0] === 1n && r2[1] === 0n) && !(r3[0] === 1n && r3[1] === 0n)) { xi24 = cand; break; }
  }
  assert(xi24 !== null && xi24[0] <= 16n);
  const X24 = Array.from({ length: 12 }, (_, j) => [BigInt((j * 11 + 3) % 73), BigInt((j * 17 + 5) % 73)]);
  const Z24 = Array.from({ length: 12 }, (_, j) => [BigInt((j * 23 + 7) % 73), BigInt((j * 29 + 11) % 73)]);

  const towerCtx = verifyKummer24Tower(p24, beta0, xi24, X24, Z24, { maxMuls: 36 });
  const { pureK24PrimalMuls, pureK24DualMuls } = verifyKummer24Pure(p24, beta0);
  const maxM24Can = verifyCanonGal24(p24, beta0, towerCtx, X24, 53);
  const xiUCtx = verifyKummer24Tower(p24, beta0, [0n, 1n], X24, Z24, { maxMuls: 25, exactMuls: 25 });
  assert.strictEqual(xiUCtx.dp24[1][1], 0n, 'expected delta in F_73 for xi = u');
  verifyCanonGal24(p24, beta0, xiUCtx, X24, 42);
  const m3 = verifyCanonGal3();

  console.log(
    `PASSED Prop 3.3 & Lem 3.9 [k=24 Kummer & k=3/24 Canon_Gal]: k=24 tower (${towerCtx.primalMulCount24} <= 36 primal & ${towerCtx.dualMulCount24} <= 36 dual F_p-muls; xi=u 25/25 muls), ` +
    `pure Kummer F_73[w]/(w^24-5) (${pureK24PrimalMuls} <= 24 primal & ${pureK24DualMuls} <= 24 dual F_p-muls, 24 shifts exact), ` +
    `k=24 w^1-pivot Canon_Gal (max ${maxM24Can} <= 53 muls + 24/24 distinct w^1 + c1=0 fallback) & k=3 (${m3} <= 6 F_p-muls).`
  );
}

module.exports = {
  buildKummer12,
  verifyKummer12AndCanonGal,
  verifyKummer24AndCanonGal3,
};
