#!/usr/bin/env node
'use strict';

/**
 * Independent BigInt verification of:
 *   - Theorem 1.1: Structural cyclotomic and polynomial pairing-family factorizations:
 *                    * BLS12 (r = Phi_12(u)), BLS24 (r = Phi_24(u)), and BN exact curve polynomials
 *                    * Rigid prime-seed simultaneous-prime-(p, r) CM curves: BW-Phi18, BW-Phi36,
 *                      BW-Phi9, and KSS18 (u = 14v', d = 18v'^2 = 2^{84.17})
 *                    * KSS16 immunity contrast (gcd(r-1, u) = 1 & Rabin irreducibility mod 11)
 *                    * Prime-power Phi_{l^b}(u) identities (l in {5,7,11,13,19}, universal l = 1 mod 3
 *                      cube-root factorization, Res(x^2+x+1, R_13) = 16 != 0 mod 13, and concrete
 *                      rigid prime-seed divisors on Phi_7, Phi_13, Phi_19, Phi_49)
 *   - Table 2:     All 7 smooth-(r-1) pairing curves from ecdlp.live (Pocklington-Lehmer deterministic
 *                  primality certificates for all 7 curve orders r, Baillie-PSW 25-base strong Miller-Rabin
 *                  + strong Lucas PRP checks for large p, p mod 12, embedding degree k = ord_r(p), exact
 *                  smooth factorizations of r-1, exact Ideal r^{1/3} values, and exact optimal divisors d,
 *                  plus CP3-240's alternative odd 2^{39.345} divisor and exact 719-bit F_{p^3} width)
 *   - Appendix A:  All 38 explicit CRT primes across 5 deployment splits:
 *                    * 30 explicit 62-bit GPU-HBM primes (4 splits):
 *                      - CP3-240 3-Level GPU-HBM Split (n1a=243, n1b=179 [Rader-384], P=2^22, 6.21 GB total HBM)
 *                      - CP3-240 Bailey 4-Step Split (n1=1, P=2^34*3^2)
 *                      - BLS12-184 3-Level GPU-HBM Split (n1a=364 [Rader-6/12], n1b=37 [Rader-36], P=2^23, 8.61 GB total HBM)
 *                      - BN-128 3-Level GPU-HBM Split (n1a=370 [Rader-36], n1b=23 [Rader-48], P=2^20*5^2, 9.21 GB total HBM)
 *                    * 8 explicit 50-bit (< 2^50, 4q < 2^52) CPU-L3 primes (1 split):
 *                      - BLS12-184 CAND_730B_P20 Split (n1a=481 [13*37], n1b=259 [7*37], n2=488893, P=2^20, 16 MiB L3 pair)
 *                  Deterministic Miller-Rabin primality, strict lcm(k*n1, P, raderLen) | (q_s - 1),
 *                  < 10 GB total GPU HBM [FFT + exact 2-base comb (unsigned on k=3, signed on even k)] across all three HBM splits,
 *                  deterministic RNS guard margins (62-bit sets), and exact RMS/Hoeffding bound (50-bit CPU set).
 */

const assert = require('assert');
const { mod, halfMod, powMod, gcd, lcm, distinctPrimeFactors, isqrt, bitLenFloat, exactTwoBaseCombGB, makeFp2 } = require('./lib/math');
const { CURVES, APPENDIX_A_SETS, CPU_BLS184_SET } = require('./lib/curves_data');

function jacobiSymbol(a, n) {
  assert(n > 0n && (n & 1n) === 1n, 'jacobiSymbol requires odd positive n');
  a = mod(a, n);
  let res = 1;
  while (a !== 0n) {
    while ((a & 1n) === 0n) {
      a >>= 1n;
      const r8 = n & 7n;
      if (r8 === 3n || r8 === 5n) res = -res;
    }
    const tmp = a; a = n; n = tmp;
    if ((a & 3n) === 3n && (n & 3n) === 3n) res = -res;
    a %= n;
  }
  return n === 1n ? res : 0;
}

function isStrongLucasProbablePrime(n) {
  if (n < 2n || (n & 1n) === 0n) return n === 2n;
  const rt = isqrt(n);
  if (rt * rt === n) return false;
  // Selfridge's Method A: first D in 5, -7, 9, -11, ... with Jacobi(D/n) = -1
  let D = 5n;
  let foundD = false;
  for (let i = 0; i < 1000; i++) {
    const j = jacobiSymbol(D, n);
    if (j === -1) { foundD = true; break; }
    if (j === 0) {
      const gD = gcd(D < 0n ? -D : D, n);
      if (gD > 1n && gD < n) return false;
    }
    D = D > 0n ? -(D + 2n) : -(D - 2n);
  }
  assert(foundD && jacobiSymbol(D, n) === -1, `Selfridge Method A failed to find D with Jacobi(D, n) = -1 for ${n}`);
  const Q = (1n - D) / 4n;
  const gQ = gcd(Q < 0n ? -Q : Q, n);
  if (gQ > 1n && gQ < n) return false;

  let d = n + 1n;
  let s = 0;
  while ((d & 1n) === 0n) { d >>= 1n; s++; }
  const bits = d.toString(2);
  let U = 1n, V = 1n, Qk = mod(Q, n);
  for (let i = 1; i < bits.length; i++) {
    U = mod(U * V, n);
    V = mod(V * V - 2n * Qk, n);
    Qk = mod(Qk * Qk, n);
    if (bits[i] === '1') {
      const nextU = halfMod(U + V, n);
      const nextV = halfMod(D * U + V, n);
      U = nextU;
      V = nextV;
      Qk = mod(Qk * Q, n);
    }
  }
  if (U === 0n || V === 0n) return true;
  for (let r = 1; r < s; r++) {
    V = mod(V * V - 2n * Qk, n);
    Qk = mod(Qk * Qk, n);
    if (V === 0n) return true;
  }
  return false;
}

function isProbablePrime(n) {
  if (n < 2n) return false;
  const primes25 = [
    2n, 3n, 5n, 7n, 11n, 13n, 17n, 19n, 23n, 29n, 31n, 37n,
    41n, 43n, 47n, 53n, 59n, 61n, 67n, 71n, 73n, 79n, 83n, 89n, 97n,
  ];
  for (const p of primes25) {
    if (n === p) return true;
    if (n % p === 0n) return false;
  }
  let d = n - 1n;
  let s = 0;
  while ((d & 1n) === 0n) { d >>= 1n; s++; }
  // Deterministic Miller-Rabin for all n < 3.317e24 (> 2^81, covering every 50b/62b Appendix A CRT prime);
  // 25 fixed prime bases + strong Lucas PRP (Baillie-PSW) for large 127-530b primes.
  for (const a of primes25) {
    if (a % n === 0n) continue;
    let x = powMod(a, d, n);
    if (x === 1n || x === n - 1n) continue;
    let comp = true;
    for (let r = 1; r < s; r++) {
      x = (x * x) % n;
      if (x === n - 1n) { comp = false; break; }
    }
    if (comp) return false;
  }
  if (n >= (1n << 81n)) {
    return isStrongLucasProbablePrime(n);
  }
  return true;
}

// Deterministic Pocklington-Lehmer primality proof for n given distinct prime factors (< 2^81) of F | (n - 1) with F > sqrt(n).
function provePrimePocklington(n, primeFactors) {
  assert(n > 2n, `Pocklington: expected n > 2, got ${n}`);
  let F = 1n;
  const seenQ = new Set();
  for (const [q, exp] of primeFactors) {
    assert(Number.isInteger(exp) && exp >= 1, `Pocklington: invalid exponent ${exp} for factor ${q}`);
    assert(!seenQ.has(q), `Pocklington: duplicate factor ${q}`);
    seenQ.add(q);
    assert(q < (1n << 81n) && isProbablePrime(q), `Pocklington factor ${q} not deterministically prime (< 2^81)`);
    F *= q ** BigInt(exp);
  }
  assert.strictEqual((n - 1n) % F, 0n, 'Pocklington: F does not divide n-1');
  if (F * F <= n) return false; // partial factorization below sqrt(n)
  for (const [q] of primeFactors) {
    let witnessed = false;
    for (let a = 2n; a < 500n && a < n; a++) {
      if (powMod(a, n - 1n, n) !== 1n) return false;
      const g = gcd(powMod(a, (n - 1n) / q, n) - 1n, n);
      if (g > 1n && g < n) return false;
      if (g === 1n) { witnessed = true; break; }
    }
    assert(witnessed, `Pocklington: no witness found for factor ${q}`);
  }
  return true;
}

// Compute exact BLS12 / BLS24 / BN seeds u and verify exact family polynomials (Theorem 1.1)
function verifyCyclotomicSeed(c) {
  if (c.id.startsWith('bls12-')) {
    // r - 1 = u^2*(u^2 - 1), so u^2 = (1 + sqrt(1 + 4*(r-1))) / 2
    const disc = 1n + 4n * (c.r - 1n);
    const s = isqrt(disc);
    assert.strictEqual(s * s, disc, `${c.id}: r is not Phi_12(u)`);
    const u2 = (1n + s) / 2n;
    const u = isqrt(u2);
    assert.strictEqual(u * u, u2, `${c.id}: u^2 is not a perfect square`);
    assert.strictEqual(u ** 4n - u ** 2n + 1n, c.r);
    assert.strictEqual(u ** 2n * (u - 1n) * (u + 1n), c.r - 1n);
    // Verify exact BLS12 base-field polynomial 3*(p - u) = (u - 1)^2 * r (zero truncating division!) + trace & CM check
    let su = null;
    for (const cand of [u, -u]) {
      if (3n * (c.p - cand) === (cand - 1n) ** 2n * c.r) { su = cand; break; }
    }
    assert(su !== null, `${c.id}: p does not match exact BLS12 3*(p - u) = (u - 1)^2 * r`);
    const tTr = su + 1n;
    assert.strictEqual((c.p + 1n - tTr) % c.r, 0n, `${c.id}: r does not divide p + 1 - t`);
    const cmBls = 4n * c.p - tTr * tTr;
    assert(cmBls > 0n && cmBls % 3n === 0n, `${c.id}: Hasse/CM D=3 check failed`);
    const yBls = isqrt(cmBls / 3n);
    assert.strictEqual(3n * yBls * yBls, cmBls, `${c.id}: exact CM equation 4p - t^2 = 3y^2 failed`);
    return su;
  }
  if (c.id === 'bls24-509') {
    // r - 1 = u^4*(u^4 - 1) => u^4 = (1 + sqrt(1 + 4*(r-1))) / 2
    const disc = 1n + 4n * (c.r - 1n);
    const s = isqrt(disc);
    assert.strictEqual(s * s, disc);
    const u4 = (1n + s) / 2n;
    const u2 = isqrt(u4);
    assert.strictEqual(u2 * u2, u4);
    const u = isqrt(u2);
    assert.strictEqual(u * u, u2);
    assert.strictEqual(u ** 8n - u ** 4n + 1n, c.r);
    assert.strictEqual(u ** 4n * (u - 1n) * (u + 1n) * (u ** 2n + 1n), c.r - 1n);
    // Verify exact BLS24 base-field polynomial 3*(p - u) = (u - 1)^2 * r (zero truncating division!) + trace & CM check
    let su = null;
    for (const cand of [u, -u]) {
      if (3n * (c.p - cand) === (cand - 1n) ** 2n * c.r) { su = cand; break; }
    }
    assert(su !== null, `${c.id}: p does not match exact BLS24 3*(p - u) = (u - 1)^2 * r`);
    const tTr = su + 1n;
    assert.strictEqual((c.p + 1n - tTr) % c.r, 0n, `${c.id}: r does not divide p + 1 - t`);
    const cmBls24 = 4n * c.p - tTr * tTr;
    assert(cmBls24 > 0n && cmBls24 % 3n === 0n, `${c.id}: Hasse/CM D=3 check failed`);
    const yBls24 = isqrt(cmBls24 / 3n);
    assert.strictEqual(3n * yBls24 * yBls24, cmBls24, `${c.id}: exact CM equation 4p - t^2 = 3y^2 failed`);
    assert.strictEqual(c.p % 24n, 1n, `${c.id}: expected p = 1 mod 24 for Proposition 3.3`);
    return su;
  }
  if (c.id.startsWith('bn')) {
    // BN family: p(u) = 36u^4 + 36u^3 + 24u^2 + 6u + 1, r(u) = p(u) - 6u^2 => p - r = 6u^2
    assert.strictEqual((c.p - c.r) % 6n, 0n, `${c.id}: (p - r) not divisible by 6`);
    const u2 = (c.p - c.r) / 6n;
    const uAbs = isqrt(u2);
    assert.strictEqual(uAbs * uAbs, u2, `${c.id}: (p - r)/6 is not a square`);
    let signedU = null;
    for (const cand of [uAbs, -uAbs]) {
      const rCand = 36n * (cand ** 4n) + 36n * (cand ** 3n) + 18n * (cand ** 2n) + 6n * cand + 1n;
      const pCand = rCand + 6n * (cand ** 2n);
      if (rCand === c.r && pCand === c.p) { signedU = cand; break; }
    }
    assert(signedU !== null, `${c.id}: (p, r) does not match BN polynomials`);
    assert.strictEqual(signedU & 1n, 1n, `${c.id}: expected odd BN seed u (Theorem 1.1(2))`);
    return signedU;
  }
  return null;
}

// Verify that k=12, p = 7 mod 12 curves admit a sparse sextic non-residue xi in {1+u, 2+u, 5+u, 8+u, 9+u} (Prop. 3.3)
function verifySparseXiFp2(p, candidates = [1n, 2n, 5n, 8n, 9n]) {
  const { pow2 } = makeFp2(p, -1n);
  const e2 = (p * p - 1n) / 2n;
  const e3 = (p * p - 1n) / 3n;
  for (const x0 of candidates) {
    const xi = [x0, 1n];
    const r2 = pow2(xi, e2);
    const r3 = pow2(xi, e3);
    if (!(r2[0] === 1n && r2[1] === 0n) && !(r3[0] === 1n && r3[1] === 0n)) return x0;
  }
  return null;
}

function verifyCurvesAndPrimes() {
  console.log('=== 2. THEOREM 1.1 CYCLOTOMIC FAMILIES, TABLE 2 CURVES & APPENDIX A CRT PRIMES ===');
  const curveMap = new Map();
  for (const c of CURVES) {
    curveMap.set(c.id, c);
    assert(isProbablePrime(c.p), `${c.id}: p not prime`);
    assert(isProbablePrime(c.r), `${c.id}: r not prime`);
    assert.strictEqual(c.p % 12n, c.pMod12, `${c.id}: p mod 12 mismatch`);
    assert.strictEqual(powMod(c.p, BigInt(c.k), c.r), 1n, `${c.id}: p^k != 1 mod r`);
    for (const q of distinctPrimeFactors(c.k)) {
      assert.notStrictEqual(powMod(c.p, BigInt(c.k) / q, c.r), 1n, `${c.id}: ord_r(p) < k`);
    }
    if (c.k === 12 && c.pMod12 === 7n) {
      const xi0 = verifySparseXiFp2(c.p);
      assert(xi0 !== null, `${c.id}: no sparse sextic non-residue xi in {1,2,5,8,9}+u`);
    } else if (c.k === 24 && c.p % 24n === 1n) {
      // Verify small QNR beta_0 (e.g. 5 on BLS24-509) gives both F_{p^2}=F_p[u]/(u^2-beta_0) and pure Kummer F_p[w]/(w^24-beta_0)
      let beta0 = null;
      for (const cand of [2n, 3n, 5n, 6n, 7n, 10n, 11n]) {
        const isQNR = powMod(cand, (c.p - 1n) / 2n, c.p) === c.p - 1n;
        const isCNR = powMod(cand, (c.p - 1n) / 3n, c.p) !== 1n;
        if (isQNR && isCNR) { beta0 = cand; break; }
      }
      assert(beta0 !== null, `${c.id}: no small 24th-power Kummer non-residue beta_0 in {2,3,5,6,7,10,11}`);
    }

    const uSeed = verifyCyclotomicSeed(c);

    let smoothProd = 1n;
    for (const [f, exp] of c.smoothFactors) {
      assert(isProbablePrime(f), `${c.id}: factor ${f} not prime`);
      smoothProd *= f ** BigInt(exp);
    }
    assert.strictEqual((c.r - 1n) % smoothProd, 0n, `${c.id}: smooth product does not divide r-1`);
    const cof = (c.r - 1n) / smoothProd;
    if (c.cofactorPrime) assert(isProbablePrime(cof), `${c.id}: remaining cofactor not prime`);
    else assert.strictEqual(cof, 1n, `${c.id}: expected complete factorization`);
    const pockFactors = (c.cofactorPrime && cof < (1n << 81n))
      ? [...c.smoothFactors, [cof, 1]]
      : c.smoothFactors;
    const pockProven = provePrimePocklington(c.r, pockFactors);
    assert(pockProven, `${c.id}: expected deterministic Pocklington proof for r`);

    const idealCbrt = bitLenFloat(c.r) / 3;
    assert(Math.abs(idealCbrt - c.expectedIdealCbrt) < 0.01, `${c.id}: ideal r^{1/3} mismatch`);

    assert.strictEqual((c.r - 1n) % c.optimalD, 0n, `${c.id}: optimalD does not divide r-1`);
    assert.strictEqual(c.optimalD % BigInt(c.k), 0n, `${c.id}: k does not divide optimalD`);
    assert(Math.abs(bitLenFloat(c.optimalD) - c.expectedOptDBits) < 0.002, `${c.id}: optimalD bits mismatch`);

    const cofNote = cof === 1n ? 'complete split' : `P_${Math.ceil(bitLenFloat(cof))}`;
    const cycNote = uSeed !== null ? (c.id.startsWith('bn') ? ' | BN(u) exact, odd u' : ` | Phi_${c.k}(u) & p(u) exact`) : '';
    console.log(
      `  PASSED ${c.id.padEnd(9)} | k=${String(c.k).padStart(2)} | log2(p)=${bitLenFloat(c.p).toFixed(2).padStart(6)} | p%12=${String(c.p % 12n).padStart(2)} | log2(r)=${bitLenFloat(c.r).toFixed(2).padStart(6)} | r^(1/3)=2^${idealCbrt.toFixed(2)} | d=2^${bitLenFloat(c.optimalD).toFixed(3)} (${cofNote}${cycNote})`
    );
  }

  const isSmooth = (val, allowed) => {
    let x = val;
    assert(x > 0n);
    for (const p of allowed) while (x % p === 0n) x /= p;
    return x === 1n;
  };
  let totalPrimes = 0;
  for (const set of APPENDIX_A_SETS) {
    const c = curveMap.get(set.curveId);
    assert.strictEqual(set.k, BigInt(c.k), `${set.name}: k mismatch`);
    assert.strictEqual(set.n1a * set.n1b, set.n1, `${set.name}: n1a*n1b != n1`);
    assert.strictEqual(set.k * set.n1 * set.n2, set.d, `${set.name}: k*n1*n2 != d`);
    assert.strictEqual((c.r - 1n) % set.d, 0n, `${set.name}: d does not divide r-1`);
    assert.strictEqual(set.d, c.optimalD, `${set.name}: d != curve optimalD`);
    assert(set.P >= 2n * set.n2 - 1n, `${set.name}: P < 2*n2 - 1`);
    assert(isSmooth(set.P, [2n, 3n, 5n]), `${set.name}: P=${set.P} is not 5-smooth`);
    if (!set.isHBM) {
      const sP = isqrt(set.P);
      assert.strictEqual(sP * sP, set.P, `${set.name}: Bailey P=${set.P} is not a perfect square`);
    }
    assert(isSmooth(set.raderLen, [2n, 3n]), `${set.name}: raderLen=${set.raderLen} is not 3-smooth`);
    for (const qf of distinctPrimeFactors(set.n1)) {
      if (qf > 5n) {
        const cycOk = (set.raderLen % (qf - 1n)) === 0n;
        const padOk = set.raderLen >= 2n * (qf - 1n) - 1n;
        assert(cycOk || padOk, `${set.name}: raderLen=${set.raderLen} does not cover outer prime factor ${qf}`);
      }
    }
    assert.strictEqual(lcm(lcm(set.k * set.n1, set.P), set.raderLen), set.reqDivisor, `${set.name}: reqDivisor != lcm(k*n1, P, raderLen)`);
    const uniq = new Set(set.primes.map(String));
    assert.strictEqual(uniq.size, set.primes.length);
    let prodQ = 1n;
    for (const q of set.primes) {
      assert(q < (1n << 62n) && q > (1n << 61n));
      assert(isProbablePrime(q));
      assert.strictEqual((q - 1n) % set.reqDivisor, 0n);
      if (set.raderLen > 1n) assert.strictEqual((q - 1n) % set.raderLen, 0n, `${set.name}: Rader-${set.raderLen} violated`);
      prodQ *= q;
      totalPrimes++;
    }
    const exactHalfBound = (set.d * (c.p - 1n) * (c.p - 1n)) / 2n;
    assert(prodQ > 2n * exactHalfBound, `${set.name}: RNS rounding margin < 1 bit`);
    const guardBits = bitLenFloat(prodQ) - bitLenFloat(exactHalfBound);
    const expGuard = { 'cp3-240': 42.2, 'bls12-184': 28.7, 'bn-128': 16.7 }[set.curveId];
    assert(Math.abs(guardBits - expGuard) < 0.1, `${set.name}: RNS guard ${guardBits.toFixed(2)} vs ${expGuard}`);
    let hbmNote = '';
    if (set.isHBM) {
      assert.strictEqual(set.pLimbs, Math.ceil(c.p.toString(2).length / 64), `${set.name}: pLimbs mismatch`);
      const fftGB = (16 * Number(set.n1b * set.n2) + 16 * Number(set.P)) / 1e9;
      const combGB = exactTwoBaseCombGB(Number(set.k), set.pLimbs, c.r.toString(2).length, set.winBits, set.signedComb);
      const expHbm = { 'cp3-240': 6.21, 'bls12-184': 8.61, 'bn-128': 9.21 }[set.curveId];
      assert(Math.abs((fftGB + combGB) - expHbm) < 0.02, `${set.name}: total GPU HBM ${(fftGB + combGB).toFixed(2)} vs ${expHbm}`);
      assert(fftGB + combGB < 9.25, `${set.name}: total GPU HBM ${(fftGB + combGB).toFixed(2)} >= 9.25 GB`);
      const stockhamGB = fftGB + combGB + (8 * Number(set.P)) / 1e9;
      assert(stockhamGB < 9.43, `${set.name}: out-of-place Stockham HBM ${stockhamGB.toFixed(3)} >= 9.43 GB`);
      hbmNote = ` | HBM=${fftGB.toFixed(2)}+${combGB.toFixed(2)}=${(fftGB + combGB).toFixed(2)} GB (Stockham ${stockhamGB.toFixed(2)} < 9.43 GB)`;
    }
    console.log(
      `  PASSED Appendix A [${set.primes.length} primes] ${set.name}: RNS guard=${guardBits.toFixed(1)}b${hbmNote}`
    );
  }
  assert.strictEqual(totalPrimes, 30);

  // Verify CP3-240 HBM primes also satisfy the CP3-240 Freeze-and-Stream split (n1a=27, n1b=179, n2=1776251, P=2^22)
  {
    const cp3Set = APPENDIX_A_SETS[0];
    const dFS = 3n ** 4n * 179n * 1776251n;
    const reqFS = lcm(lcm(3n * 27n * 179n, 1n << 22n), 384n);
    assert.strictEqual((curveMap.get('cp3-240').r - 1n) % dFS, 0n, 'CP3-240 FS d does not divide r-1');
    for (const q of cp3Set.primes) {
      assert.strictEqual((q - 1n) % reqFS, 0n, `CP3-240 FS prime ${q} violates reqFS=${reqFS}`);
    }
  }

  // Appendix A (CPU L3-Resident Split): verify exported CPU_BLS184_SET
  {
    const c = curveMap.get(CPU_BLS184_SET.curveId);
    assert.strictEqual((c.r - 1n) % CPU_BLS184_SET.d, 0n, 'CAND_730B_P20: d does not divide r-1');
    assert.strictEqual(CPU_BLS184_SET.k * CPU_BLS184_SET.n1 * CPU_BLS184_SET.n2, CPU_BLS184_SET.d);
    assert.strictEqual(gcd(CPU_BLS184_SET.n1 * CPU_BLS184_SET.n2, CPU_BLS184_SET.k), 1n, 'CAND_730B_P20: gcd(n, k) != 1 breaks kappa = kappa_bar = 1');
    assert(CPU_BLS184_SET.P >= 2n * CPU_BLS184_SET.n2 - 1n);
    const reqDiv = lcm(lcm(CPU_BLS184_SET.k * CPU_BLS184_SET.n1, CPU_BLS184_SET.P), CPU_BLS184_SET.raderLen);
    assert.strictEqual(reqDiv, 1175674945536n);
    const uniqCpu = new Set(CPU_BLS184_SET.primes.map(String));
    assert.strictEqual(uniqCpu.size, 8);
    let prodQ50 = 1n;
    for (const q of CPU_BLS184_SET.primes) {
      assert(q < (1n << 50n) && q > (1n << 49n), `CAND_730B_P20: prime ${q} not in (2^49, 2^50)`);
      assert(4n * q < (1n << 52n), `CAND_730B_P20: 4q >= 2^52 breaks IFMA52 Harvey lazy bound`);
      assert(isProbablePrime(q), `CAND_730B_P20: ${q} not prime`);
      assert.strictEqual((q - 1n) % reqDiv, 0n, `CAND_730B_P20: ${q}-1 not divisible by ${reqDiv}`);
      prodQ50 *= q;
    }
    const log2Q50 = bitLenFloat(prodQ50);
    const log2p = bitLenFloat(c.p);
    const log2d = bitLenFloat(CPU_BLS184_SET.d);
    // Centered lifts in [-(p-1)/2, (p-1)/2]: RMS sigma = sqrt(d)*(p^2 - 1) / 12; Hoeffding A = (p-1)^2 / 4 (IEEE-754 double Q/2)
    const log2Sigma = 0.5 * log2d + 2 * log2p - Math.log2(12);
    const sigmaRatioBits = (log2Q50 - 1) - log2Sigma;
    const hoeffRatioBits = (log2Q50 - 1) - (0.5 * log2d + 2 * (log2p - 1));
    const hoeffExp = 0.5 * Math.pow(2, 2 * hoeffRatioBits);
    assert(Math.abs(log2Q50 - 399.53) < 0.01);
    assert(Math.abs(log2Sigma - 383.13) < 0.01);
    assert(Math.abs(sigmaRatioBits - 15.40) < 0.01, `CAND_730B_P20: sigmaRatioBits ${sigmaRatioBits} != 15.40`);
    assert(hoeffExp > 1.04e8, `CAND_730B_P20: Hoeffding exponent ${hoeffExp} too small`);
    assert(hoeffExp / 12 > 8.69e6, `CAND_730B_P20: per-orbit Hoeffding exponent ${hoeffExp / 12} too small`);
    console.log(
      `  PASSED Appendix A [8 x 50b primes] ${CPU_BLS184_SET.name}: log2(Q)=${log2Q50.toFixed(2)}, (Q/2)/sigma=2^${sigmaRatioBits.toFixed(2)}, Hoeffding [IEEE-754 Q/2]<=2*exp(-${hoeffExp.toExponential(2)}) [per-orbit <=2*exp(-${(hoeffExp / 12).toExponential(2)})]`
    );
  }

  // Theorem 1.1 generalization: verify genuine simultaneous-prime (p(u), r(u)) CM-discriminant-3 pairing curves
  // for rigid prime-u BW-Phi18 (k=18, 9|k), BW-Phi36 (k=36, 9|k), and BW-Phi9 (k=9), PLUS rigid-seed KSS18
  // (k=18, u=14*v' with v' prime) and the KSS16 immunity contrast (r(0) != 1)!
  const rigidExamples = [
    {
      name: 'BW-Phi18 (9|k, Phi_18)',
      k: 18n,
      u: 4398046549573n,
      rFn: (u) => u ** 6n - u ** 3n + 1n,
      tFn: (u) => u ** 4n - u + 1n,
      numYFn: (u, r) => -(u ** 4n) - 2n * (u ** 3n) - u + 1n - 6n * r,
      pockFactors: (u) => [[u, 3]],
      dFn: (u) => lcm(18n, u * u),
    },
    {
      name: 'BW-Phi36 (9|k, Phi_36)',
      k: 36n,
      u: 4246609n,
      rFn: (u) => u ** 12n - u ** 6n + 1n,
      tFn: (u) => u ** 7n - u + 1n,
      numYFn: (u, r) => -(u ** 7n) - 2n * (u ** 6n) - u + 1n - 6n * r,
      pockFactors: (u) => [[u, 6]],
      dFn: (u) => lcm(36n, u ** 4n),
    },
    {
      name: 'BW-Phi9 (k=9, Phi_9)',
      k: 9n,
      u: 4398047564597n,
      rFn: (u) => u ** 6n + u ** 3n + 1n,
      tFn: (u) => -(u ** 5n) - u * u + 1n,
      numYFn: (u, r) => -(u ** 5n) - 2n * (u ** 3n) + u * u - 1n + 6n * r,
      pockFactors: (u) => [[u, 3], [2n, 1]],
      dFn: (u) => lcm(9n, u * u),
    },
  ];
  for (const ex of rigidExamples) {
    assert(ex.u < (1n << 81n) && isProbablePrime(ex.u), `${ex.name}: u not deterministically prime`);
    const r = ex.rFn(ex.u);
    assert(provePrimePocklington(r, ex.pockFactors(ex.u)), `${ex.name}: deterministic Pocklington certificate failed for r`);
    const t = ex.tFn(ex.u);
    const numY = ex.numYFn(ex.u, r);
    assert.strictEqual(numY % 3n, 0n, `${ex.name}: y not integer`);
    const y = numY / 3n;
    assert(y !== 0n, `${ex.name}: degenerate y = 0`);
    const p4 = t * t + 3n * y * y;
    assert.strictEqual(p4 % 4n, 0n, `${ex.name}: p not integer`);
    const p = p4 / 4n;
    assert(p > 0n && 4n * p > t * t, `${ex.name}: Hasse bound |t| < 2*sqrt(p) violated`);
    assert(isProbablePrime(p), `${ex.name}: p not prime`);
    assert.strictEqual((p + 1n - t) % r, 0n, `${ex.name}: r does not divide p+1-t`);
    assert.strictEqual(powMod(p, ex.k, r), 1n, `${ex.name}: p^k != 1 mod r`);
    assert(powMod(p, ex.k / 3n, r) !== 1n, `${ex.name}: ord_r(p) < k`);
    if (ex.k % 2n === 0n) assert(powMod(p, ex.k / 2n, r) !== 1n, `${ex.name}: ord_r(p) < k`);
    const d = ex.dFn(ex.u);
    assert.strictEqual((r - 1n) % d, 0n, `${ex.name}: d does not divide r-1`);
    assert.strictEqual(d % ex.k, 0n, `${ex.name}: k does not divide d`);
    console.log(
      `  PASSED Thm 1.1 rigid prime-u ${ex.name}: u=${ex.u} (prime, Pocklington r OK), log2(p)=${bitLenFloat(p).toFixed(2)}, log2(r)=${bitLenFloat(r).toFixed(2)}, d=2^${bitLenFloat(d).toFixed(2)} (ideal r^(1/3)=2^${(bitLenFloat(r)/3).toFixed(2)})`
    );
  }

  // KSS18 rigid prime v' (u = 14*v', BOTH p(u) and r(u) prime, exact trace t(u), ord_r(p) = 18, exact O~(r^{1/3}) via d = 18*v'^2)
  {
    const vp = 1099511718301n;
    assert(isProbablePrime(vp), 'KSS18: v\' not prime');
    const v = 2n * vp, u = 7n * v;
    const rNum = u ** 6n + 37n * u ** 3n + 343n;
    const pNum = u ** 8n + 5n * u ** 7n + 7n * u ** 6n + 37n * u ** 5n + 188n * u ** 4n + 259n * u ** 3n + 343n * u ** 2n + 1763n * u + 2401n;
    const tNum = u ** 4n + 16n * u + 7n;
    assert.strictEqual(rNum % 343n, 0n, 'KSS18: r(u) numerator not divisible by 343');
    assert.strictEqual(pNum % 21n, 0n, 'KSS18: p(u) numerator not divisible by 21');
    assert.strictEqual(tNum % 7n, 0n, 'KSS18: t(u) numerator not divisible by 7');
    const r = rNum / 343n;
    const p = pNum / 21n;
    const t = tNum / 7n;
    assert(isProbablePrime(r) && isProbablePrime(p), 'KSS18: p or r not prime');
    const cm18 = 4n * p - t * t;
    assert(cm18 > 0n && cm18 % 3n === 0n, 'KSS18: Hasse/CM D=3 check failed');
    const y18 = isqrt(cm18 / 3n);
    assert.strictEqual(3n * y18 * y18, cm18, 'KSS18: exact CM equation 4p - t^2 = 3y^2 failed');
    assert.strictEqual((p + 1n - t) % r, 0n, 'KSS18: r does not divide p+1-t');
    assert.strictEqual(powMod(p, 18n, r), 1n);
    assert(powMod(p, 9n, r) !== 1n && powMod(p, 6n, r) !== 1n);
    const dKss = 18n * vp * vp;
    assert.strictEqual((r - 1n) % dKss, 0n);
    console.log(
      `  PASSED Thm 1.1 rigid KSS18 (k=18): v'=${vp} (prime, u=14v'), log2(p)=${bitLenFloat(p).toFixed(2)}, log2(r)=${bitLenFloat(r).toFixed(2)}, d=18v'^2=2^${bitLenFloat(dKss).toFixed(2)} (ideal r^(1/3)=2^${(bitLenFloat(r)/3).toFixed(2)})`
    );
  }

  // KSS16 contrast (r(0) = 625/61250 != 1 => no algebraic u^j factor of r-1; gcd(r-1, u) = 1)
  // Plus Rabin irreducibility proof of f(u) = u^8 + 48u^4 - 60625 mod 11 (=> Q-irreducible by Gauss's lemma!)
  {
    const u16 = 17179930485n;
    const r16Num = u16 ** 8n + 48n * u16 ** 4n + 625n;
    const p16Num = u16 ** 10n + 2n * u16 ** 9n + 5n * u16 ** 8n + 48n * u16 ** 6n + 152n * u16 ** 5n + 240n * u16 ** 4n + 625n * u16 ** 2n + 2398n * u16 + 3125n;
    const t16Num = 2n * (u16 ** 5n) + 41n * u16 + 35n;
    assert.strictEqual(r16Num % 61250n, 0n, 'KSS16: r(u) numerator not divisible by 61250');
    assert.strictEqual(p16Num % 980n, 0n, 'KSS16: p(u) numerator not divisible by 980');
    assert.strictEqual(t16Num % 35n, 0n, 'KSS16: t(u) numerator not divisible by 35');
    const r16 = r16Num / 61250n;
    const p16 = p16Num / 980n;
    const t16 = t16Num / 35n;
    assert(isProbablePrime(r16) && isProbablePrime(p16), 'KSS16: p or r not prime');
    const cm16 = 4n * p16 - t16 * t16;
    assert(cm16 > 0n, 'KSS16: Hasse bound failed');
    const y16 = isqrt(cm16);
    assert.strictEqual(y16 * y16, cm16, 'KSS16: exact CM equation 4p - t^2 = y^2 failed');
    assert.strictEqual((p16 + 1n - t16) % r16, 0n, 'KSS16: r does not divide p+1-t');
    assert.strictEqual(powMod(p16, 16n, r16), 1n);
    assert(powMod(p16, 8n, r16) !== 1n);
    assert.strictEqual(gcd(r16 - 1n, u16), 1n);

    // Rabin irreducibility test over F_11 for f(u) = u^8 + 48u^4 - 60625 === u^8 + 4u^4 + 7 (mod 11)
    const Q = 11;
    const mQ = (x) => ((x % Q) + Q) % Q;
    const invQ = (a) => { a = mQ(a); for (let x = 1; x < Q; x++) if ((a * x) % Q === 1) return x; throw new Error('invQ'); };
    const trimP = (a) => { const r = a.slice(); while (r.length > 1 && r[r.length - 1] === 0) r.pop(); return r; };
    const modP = (a, b) => {
      const r = a.slice();
      const db = b.length - 1;
      if (db === 0) return [0];
      const invLb = invQ(b[db]);
      for (let i = r.length - 1; i >= db; i--) {
        if (r[i] === 0) continue;
        const c = (r[i] * invLb) % Q;
        for (let j = 0; j <= db; j++) r[i - db + j] = mQ(r[i - db + j] - c * b[j]);
      }
      return trimP(r);
    };
    const mulModP = (a, b, f) => {
      const r = new Array(a.length + b.length - 1).fill(0);
      for (let i = 0; i < a.length; i++) for (let j = 0; j < b.length; j++) r[i + j] = (r[i + j] + a[i] * b[j]) % Q;
      return modP(r, f);
    };
    const powModP = (base, exp, f) => {
      let res = [1], b = modP(base, f), e = exp;
      while (e > 0n) { if (e & 1n) res = mulModP(res, b, f); b = mulModP(b, b, f); e >>= 1n; }
      return res;
    };
    const gcdP = (a, b) => {
      a = trimP(a); b = trimP(b);
      while (!(b.length === 1 && b[0] === 0)) { const t = modP(a, b); a = b; b = t; }
      const invL = invQ(a[a.length - 1]);
      return a.map((c) => (c * invL) % Q);
    };
    const subX = (a) => { const r = a.slice(); if (r.length < 2) r.push(0); r[1] = mQ(r[1] - 1); return trimP(r); };
    const f11 = [mQ(-60625), 0, 0, 0, mQ(48), 0, 0, 0, 1]; // [7, 0, 0, 0, 4, 0, 0, 0, 1]
    assert.deepStrictEqual(f11, [7, 0, 0, 0, 4, 0, 0, 0, 1]);
    assert.deepStrictEqual(powModP([0, 1], 11n ** 8n, f11), [0, 1], 'KSS16 f mod 11: u^(11^8) != u');
    for (const m of [1n, 2n, 4n]) {
      const g = gcdP(f11, subX(powModP([0, 1], 11n ** m, f11)));
      assert.deepStrictEqual(g, [1], `KSS16 f mod 11 has factor of deg | ${m}`);
    }
    console.log(
      `  PASSED Thm 1.1 contrast KSS16 (k=16): u=${u16}, log2(p)=${bitLenFloat(p16).toFixed(2)}, log2(r)=${bitLenFloat(r16).toFixed(2)}, gcd(r-1, u)=1; f mod 11 = u^8+4u^4+7 verified irreducible (Rabin => Q-irreducible)`
    );
  }

  // Theorem 1.1(3): Prime-power cyclotomic Phi_{l^b}(u) - 1 = x(x+1)Q_l(x) (x = u^{l^{b-1}})
  // Exact Z[x] identities for l in {5, 7, 11, 13}, l=13 resultant Res(x^2+x+1, R_13) = 16 != 0 mod 13,
  // and concrete prime-seed cube-root divisors for Phi_7(u), Phi_13(u), and Phi_49(u) (b = 2).
  {
    const mulPolyZ = (a, b) => {
      const out = new Array(a.length + b.length - 1).fill(0n);
      for (let i = 0; i < a.length; i++) for (let j = 0; j < b.length; j++) out[i + j] += a[i] * b[j];
      return out;
    };
    const evalPolyZ = (p, x) => p.reduceRight((acc, c) => acc * x + c, 0n);
    for (const ell of [5, 7, 11, 13, 19]) {
      const phiMinus1 = Array.from({ length: ell }, (_, i) => (i === 0 ? 0n : 1n)); // x + x^2 + ... + x^{l-1}
      const qEll = Array.from({ length: ell - 2 }, (_, i) => (i % 2 === 0 ? 1n : 0n)); // sum_{j=0}^{(l-3)/2} x^{2j}
      assert.deepStrictEqual(mulPolyZ([0n, 1n, 1n], qEll), phiMinus1, `Phi_${ell}(x)-1 != x(x+1)Q_${ell}(x)`);
      assert.strictEqual(evalPolyZ(qEll, 0n), 1n);
      assert.strictEqual(evalPolyZ(qEll, -1n), BigInt((ell - 1) / 2));
      assert.strictEqual(gcd(BigInt(ell), evalPolyZ(qEll, -1n)), 1n);
      // Universal l = 1 (mod 3) rigid O~(r^{1/3}) factorization: Phi_l(x) - 1 = x * (x^m - 1)/(x - 1) * (x^{2m} + x^m + 1)
      if (ell % 3 === 1) {
        const m3 = (ell - 1) / 3;
        const facM = Array.from({ length: m3 + 1 }, (_, i) => (i === 0 ? 0n : 1n)); // x + x^2 + ... + x^m
        const cofS = Array.from({ length: 2 * m3 + 1 }, (_, i) => (i === 0 || i === m3 || i === 2 * m3 ? 1n : 0n));
        assert.deepStrictEqual(mulPolyZ(facM, cofS), phiMinus1, `Phi_${ell}(x)-1 != x((x^m-1)/(x-1))(x^{2m}+x^m+1)`);
        assert.strictEqual(evalPolyZ(cofS, 0n), 1n);
        assert.notStrictEqual((3n ** BigInt(m3 - 1)) % BigInt(ell), 0n);
      }
    }
    // Exact l=13 factorization: Phi_13(x) - 1 = x(x+1)(x^2+x+1) * R_13(x)
    const r13Poly = mulPolyZ(mulPolyZ([1n, -1n, 1n], [1n, 0n, 1n]), [1n, 0n, -1n, 0n, 1n]);
    const xFac13 = mulPolyZ([0n, 1n, 1n], [1n, 1n, 1n]);
    assert.deepStrictEqual(mulPolyZ(xFac13, r13Poly), Array.from({ length: 13 }, (_, i) => (i === 0 ? 0n : 1n)));
    assert.strictEqual(evalPolyZ(r13Poly, 0n), 1n);
    assert.strictEqual(evalPolyZ(r13Poly, -1n), 6n);
    // Reduce R_13(x) mod (x^2 + x + 1) => exact remainder -4x, so Res(x^2+x+1, R_13) = N(-4*w_3) = 16 != 0 mod 13
    const rem13 = r13Poly.slice();
    for (let i = rem13.length - 1; i >= 2; i--) {
      const c = rem13[i];
      rem13[i] = 0n;
      rem13[i - 1] -= c;
      rem13[i - 2] -= c;
    }
    assert.strictEqual(rem13[0], 0n);
    assert.strictEqual(rem13[1], -4n);
    const res13 = rem13[0] * rem13[0] - rem13[0] * rem13[1] + rem13[1] * rem13[1]; // norm in Z[w_3]
    assert.strictEqual(res13, 16n);
    assert.notStrictEqual(res13 % 13n, 0n);

    // Concrete prime-seed instances for Phi_7(u), Phi_13(u), Phi_19(u), and Phi_49(u)
    const u7 = 4398046511653n;
    assert(isProbablePrime(u7));
    const r7 = (u7 ** 7n - 1n) / (u7 - 1n);
    assert(isProbablePrime(r7));
    const d7 = lcm(7n, u7 * (u7 + 1n));
    assert.strictEqual((r7 - 1n) % d7, 0n);
    assert(Math.abs(bitLenFloat(d7) - bitLenFloat(r7) / 3) < 3.0);

    const u13 = 2097211n;
    assert(isProbablePrime(u13));
    const r13 = (u13 ** 13n - 1n) / (u13 - 1n);
    assert(isProbablePrime(r13));
    const d13 = lcm(13n, u13 * (u13 + 1n) * (u13 * u13 + u13 + 1n));
    assert.strictEqual((r13 - 1n) % d13, 0n);
    assert(Math.abs(bitLenFloat(d13) - bitLenFloat(r13) / 3) < 4.0);

    // Concrete prime-seed instance for Phi_19(u) (l = 19 === 1 mod 3 & 3 mod 4 -> D=19 Brezing-Weng, m = 6)
    const u19 = 16519n;
    assert(isProbablePrime(u19));
    const r19 = (u19 ** 19n - 1n) / (u19 - 1n);
    assert(isProbablePrime(r19));
    const d19 = lcm(19n, u19 * ((u19 ** 6n - 1n) / (u19 - 1n)));
    assert.strictEqual((r19 - 1n) % d19, 0n);
    assert(Math.abs(bitLenFloat(d19) - bitLenFloat(r19) / 3) < 5.0);

    const u49 = 5n, x49 = u49 ** 7n;
    const r49 = (x49 ** 7n - 1n) / (x49 - 1n);
    assert(isProbablePrime(r49));
    const d49 = lcm(49n, x49 * (x49 + 1n));
    assert.strictEqual((r49 - 1n) % d49, 0n);
    assert(Math.abs(bitLenFloat(d49) - bitLenFloat(r49) / 3) < 6.0);
    console.log(
      `  PASSED Thm 1.1(3) prime-power Phi_{l^b}(u): exact x(x+1)Q_l(x) for l in {5,7,11,13,19}, universal l=1(mod 3) factor x(x^m-1)/(x-1), Res(x^2+x+1, R_13)=16!=0 mod 13, ` +
      `& rigid O~(r^{1/3}) prime-seed divisors on Phi_7 (r=2^${bitLenFloat(r7).toFixed(1)}, d=2^${bitLenFloat(d7).toFixed(1)}), ` +
      `Phi_13 (r=2^${bitLenFloat(r13).toFixed(1)}, d=2^${bitLenFloat(d13).toFixed(1)}), Phi_19 (r=2^${bitLenFloat(r19).toFixed(1)}, d=2^${bitLenFloat(d19).toFixed(1)}), & Phi_49 (r=2^${bitLenFloat(r49).toFixed(1)}, d=2^${bitLenFloat(d49).toFixed(1)}).`
    );
  }

  // Table 2 note & Remark 6.1: verify CP3-240 alternative odd divisor and exact 719-bit F_{p^3} width
  const cp3 = curveMap.get('cp3-240');
  const dAltCP3 = 3n * 131063n * 1776251n;
  assert.strictEqual((cp3.r - 1n) % dAltCP3, 0n);
  assert((dAltCP3 & 1n) === 1n && Math.abs(bitLenFloat(dAltCP3) - 39.345) < 0.002);
  const exactFp3Bits = (cp3.p ** 3n).toString(2).length;
  assert.strictEqual(exactFp3Bits, 719, `CP3-240 exact F_{p^3} width ${exactFp3Bits} != 719`);
  console.log(`  PASSED Table 2 note & Rem 6.1 [CP3-240]: odd d_alt = 3*131063*1776251 = 2^${bitLenFloat(dAltCP3).toFixed(3)} | (r-1), exact F_{p^3}=${exactFp3Bits}b.`);

  console.log(`ALL 7 CURVES, GENERALIZED BLS-k CYCLOTOMIC FAMILIES & ALL ${totalPrimes + 8} EXPLICIT CRT PRIMES (30 x 62b GPU + 8 x 50b CPU) VERIFIED.\n`);
}

if (require.main === module) {
  verifyCurvesAndPrimes();
}

module.exports = { CURVES, APPENDIX_A_SETS, CPU_BLS184_SET, verifyCurvesAndPrimes };
