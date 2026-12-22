'use strict';

/**
 * Shared zero-dependency arbitrary-precision & small-field math helpers
 * for the cyclic-correlation-gaussian-period-dlp verification suite.
 */

const assert = require('assert');

function mod(a, m) {
  const r = a % m;
  return r < 0n ? r + m : r;
}

// Exact modular halving (x / 2 mod m) for odd modulus m > 0.
function halfMod(x, m) {
  const y = mod(x, m);
  return (y & 1n) === 0n ? (y >> 1n) : ((y + m) >> 1n);
}

function posMod(a, m) {
  const r = a % m;
  return r < 0 ? r + m : r;
}

function powMod(a, e, m) {
  let res = 1n;
  a = mod(a, m);
  while (e > 0n) {
    if (e & 1n) res = (res * a) % m;
    a = (a * a) % m;
    e >>= 1n;
  }
  return res;
}

// Safe across the full 53-bit JS integer range (avoids 32-bit truncation of `e & 1`)
function powModNum(a, e, m) {
  let res = 1;
  a %= m;
  if (a < 0) a += m;
  while (e > 0) {
    if (e % 2 === 1) res = (res * a) % m;
    a = (a * a) % m;
    e = Math.floor(e / 2);
  }
  return res;
}

function gcd(a, b) {
  a = a < 0n ? -a : a;
  b = b < 0n ? -b : b;
  while (b !== 0n) {
    const t = a % b;
    a = b;
    b = t;
  }
  return a;
}

function lcm(a, b) {
  return (a / gcd(a, b)) * b;
}

// Sorted distinct prime factors of positive integer n (BigInt or safe integer Number; returns BigInt[]).
function distinctPrimeFactors(n) {
  let x = typeof n === 'bigint' ? n : BigInt(n);
  assert(x > 0n, `distinctPrimeFactors requires positive integer, got ${n}`);
  const facs = [];
  if ((x & 1n) === 0n) {
    facs.push(2n);
    while ((x & 1n) === 0n) x >>= 1n;
  }
  for (let f = 3n; f * f <= x; f += 2n) {
    if (x % f === 0n) {
      facs.push(f);
      while (x % f === 0n) x /= f;
    }
  }
  if (x > 1n) facs.push(x);
  return facs;
}

function isqrt(n) {
  if (n < 2n) return n;
  let x = 1n << BigInt((n.toString(2).length + 1) >> 1);
  while (true) {
    const y = (x + n / x) >> 1n;
    if (y >= x) return x;
    x = y;
  }
}

function bitLenFloat(n) {
  assert(typeof n === 'bigint' && n > 0n, `bitLenFloat requires positive BigInt, got ${n}`);
  const s = n.toString(2);
  const top = parseInt(s.slice(0, 52), 2);
  return (s.length - Math.min(52, s.length)) + Math.log2(top);
}

// Deterministic Miller-Rabin for all n < 2^64 (Sinclair 7-base set)
function isPrime64(n) {
  assert(n < (1n << 64n), `isPrime64 deterministic bases require n < 2^64, got ${n}`);
  if (n < 2n) return false;
  for (const p of [2n, 3n, 5n, 7n, 11n, 13n, 17n, 19n, 23n, 29n, 31n, 37n]) {
    if (n === p) return true;
    if (n % p === 0n) return false;
  }
  let d = n - 1n;
  let s = 0;
  while ((d & 1n) === 0n) { d >>= 1n; s++; }
  for (const a of [2n, 325n, 9375n, 28178n, 450775n, 9780504n, 1795265022n]) {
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
  return true;
}

function exactTwoBaseCombGB(k, pLimbs, rBitLen, winBits, signed) {
  const elemBytes = k * pLimbs * 8;
  const rIntBits = Math.ceil(rBitLen);
  const W = Math.ceil(rIntBits / winBits);
  const fullEntries = signed ? (2 ** (winBits - 1)) : (2 ** winBits);
  const topBits = rIntBits - (W - 1) * winBits;
  const topEntries = signed ? (2 ** Math.max(0, topBits - 1)) : (2 ** topBits);
  return (2 * ((W - 1) * fullEntries + topEntries) * elemBytes) / 1e9;
}

function inv3x3Big(M, P) {
  const A = M.map((row, i) => [...row, i === 0 ? 1n : 0n, i === 1 ? 1n : 0n, i === 2 ? 1n : 0n]);
  for (let col = 0; col < 3; col++) {
    let piv = col;
    while (piv < 3 && A[piv][col] === 0n) piv++;
    assert(piv < 3, 'inv3x3Big singular matrix');
    [A[col], A[piv]] = [A[piv], A[col]];
    const inv = powMod(A[col][col], P - 2n, P);
    for (let j = 0; j < 6; j++) A[col][j] = (A[col][j] * inv) % P;
    for (let i = 0; i < 3; i++) {
      if (i === col) continue;
      const f = A[i][col];
      for (let j = 0; j < 6; j++) A[i][j] = mod(A[i][j] - f * A[col][j], P);
    }
  }
  return A.map((row) => row.slice(3));
}

function inv3x3Num(M, p) {
  const A = M.map((row, i) => [...row, i === 0 ? 1 : 0, i === 1 ? 1 : 0, i === 2 ? 1 : 0]);
  for (let col = 0; col < 3; col++) {
    let piv = col;
    while (piv < 3 && A[piv][col] === 0) piv++;
    assert(piv < 3, 'inv3x3Num singular matrix');
    [A[col], A[piv]] = [A[piv], A[col]];
    const inv = powModNum(A[col][col], p - 2, p);
    for (let j = 0; j < 6; j++) A[col][j] = (A[col][j] * inv) % p;
    for (let i = 0; i < 3; i++) {
      if (i === col) continue;
      const f = A[i][col];
      for (let j = 0; j < 6; j++) {
        let v = (A[i][j] - f * A[col][j]) % p;
        if (v < 0) v += p;
        A[i][j] = v;
      }
    }
  }
  return A.map((row) => row.slice(3));
}

// F_{p^2} = F_p[u]/(u^2 - beta0) (default beta0 = -1n for u^2 + 1)
function makeFp2(p, beta0 = -1n) {
  const add2 = (x, y) => [mod(x[0] + y[0], p), mod(x[1] + y[1], p)];
  const mul2 = (x, y) => [
    mod(x[0] * y[0] + beta0 * x[1] * y[1], p),
    mod(x[0] * y[1] + x[1] * y[0], p),
  ];
  const conj2 = (x) => [x[0], mod(-x[1], p)];
  const pow2 = (x, e) => {
    let res = [1n, 0n], b = x;
    while (e > 0n) { if (e & 1n) res = mul2(res, b); b = mul2(b, b); e >>= 1n; }
    return res;
  };
  return { add2, mul2, conj2, pow2 };
}

// F_{p^3} = F_p[u]/(u^3 - nr)
function makeFp3Cubic(p, nr) {
  const add3 = (a, b) => [mod(a[0] + b[0], p), mod(a[1] + b[1], p), mod(a[2] + b[2], p)];
  const mul3 = (a, b) => [
    mod(a[0] * b[0] + nr * (a[1] * b[2] + a[2] * b[1]), p),
    mod(a[0] * b[1] + a[1] * b[0] + nr * a[2] * b[2], p),
    mod(a[0] * b[2] + a[1] * b[1] + a[2] * b[0], p),
  ];
  const scale3 = (s, a) => [mod(s * a[0], p), mod(s * a[1], p), mod(s * a[2], p)];
  const pow3 = (a, e) => {
    let res = [1n, 0n, 0n], b = a;
    while (e > 0n) { if (e & 1n) res = mul3(res, b); b = mul3(b, b); e >>= 1n; }
    return res;
  };
  return { add3, mul3, scale3, pow3 };
}

// F_{p^3} = F_p[u]/(u^3 + a1*u + a0)
function makeFp3Depressed(p, a1, a0) {
  const add3 = (a, b) => [mod(a[0] + b[0], p), mod(a[1] + b[1], p), mod(a[2] + b[2], p)];
  const mul3 = (a, b) => {
    const t0 = a[0] * b[0];
    const t1 = a[0] * b[1] + a[1] * b[0];
    const t2 = a[0] * b[2] + a[1] * b[1] + a[2] * b[0];
    const t3 = a[1] * b[2] + a[2] * b[1];
    const t4 = a[2] * b[2];
    return [
      mod(t0 - a0 * t3, p),
      mod(t1 - a1 * t3 - a0 * t4, p),
      mod(t2 - a1 * t4, p),
    ];
  };
  const pow3 = (a, e) => {
    let res = [1n, 0n, 0n], b = a;
    while (e > 0n) { if (e & 1n) res = mul3(res, b); b = mul3(b, b); e >>= 1n; }
    return res;
  };
  return { add3, mul3, pow3 };
}

// Find the smallest primitive root modulo odd prime `p`.
function findPrimitiveRoot(p) {
  const facs = distinctPrimeFactors(p - 1n);
  for (let a = 2n; a < p; a++) {
    if (facs.every((f) => powMod(a, (p - 1n) / f, p) !== 1n)) return a;
  }
  throw new Error(`findPrimitiveRoot: no primitive root found mod ${p}`);
}

// Find an exact `ord`-th primitive root of unity modulo prime `q` (requires ord | (q - 1)).
function findOrderRoot(ord, q) {
  const ordBig = BigInt(ord);
  assert.strictEqual((q - 1n) % ordBig, 0n, `findOrderRoot: ${ord} does not divide ${q} - 1`);
  const facs = distinctPrimeFactors(ordBig);
  for (let a = 2n; a < q; a++) {
    const w = powMod(a, (q - 1n) / ordBig, q);
    if (w !== 1n && facs.every((f) => powMod(w, ordBig / f, q) !== 1n)) return w;
  }
  throw new Error(`findOrderRoot: no order-${ord} root found mod ${q}`);
}

// Reusable power-of-2 BigInt radix-2 Cooley-Tukey NTT of length `P`.
function makeRadix2NttBig(P) {
  assert(P >= 2 && (P & (P - 1)) === 0, `makeRadix2NttBig requires power-of-2 P >= 2, got ${P}`);
  const bits = Math.round(Math.log2(P));
  const bitRev = Array.from({ length: P }, (_, i) => {
    let x = i, rv = 0;
    for (let b = 0; b < bits; b++) { rv = (rv << 1) | (x & 1); x >>= 1; }
    return rv;
  });
  return (arr, q, root, isInv = false) => {
    const out = arr.slice();
    for (let i = 0; i < P; i++) {
      const j = bitRev[i];
      if (i < j) { const t = out[i]; out[i] = out[j]; out[j] = t; }
    }
    for (let len = 2; len <= P; len <<= 1) {
      const half = len >> 1;
      const wLen = powMod(root, BigInt(P / len), q);
      for (let i = 0; i < P; i += len) {
        let w = 1n;
        for (let j = 0; j < half; j++) {
          const u = out[i + j];
          const v = (out[i + j + half] * w) % q;
          out[i + j] = (u + v) % q;
          out[i + j + half] = (u - v + q) % q;
          w = (w * wLen) % q;
        }
      }
    }
    if (isInv) {
      const invP = powMod(BigInt(P), q - 2n, q);
      for (let i = 0; i < P; i++) out[i] = (out[i] * invP) % q;
    }
    return out;
  };
}

// Construct F_{p^3} = F_p[u]/(u^3 + a1*u + cIrr), generator g of mu_r, Frobenius, trace, and normal/dual converters.
function buildFp3NormalContext(p, r, a1 = 1n) {
  assert.strictEqual((p * p * p - 1n) % r, 0n, `buildFp3NormalContext: r=${r} does not divide p^3 - 1`);
  let cIrr = 0n;
  for (let c = 1n; c < p; c++) {
    let hasRoot = false;
    for (let x = 0n; x < p; x++) {
      if (mod(x * x * x + a1 * x + c, p) === 0n) { hasRoot = true; break; }
    }
    if (!hasRoot) { cIrr = c; break; }
  }
  assert(cIrr !== 0n, `buildFp3NormalContext: no irreducible depressed cubic found mod ${p}`);
  const { add3, mul3, pow3 } = makeFp3Depressed(p, a1, cIrr);
  const frob3 = (x) => pow3(x, p);
  const tr3 = (x) => mod(3n * x[0] - 2n * a1 * x[2], p);
  const cof = (p * p * p - 1n) / r;
  let g = [1n, 0n, 0n];
  for (let t = 1n; t < p; t++) {
    const cand = pow3([t, 1n, 0n], cof);
    if (cand[0] !== 1n || cand[1] !== 0n || cand[2] !== 0n) { g = cand; break; }
  }
  assert(g[0] !== 1n || g[1] !== 0n || g[2] !== 0n, `buildFp3NormalContext: failed to find nontrivial generator g`);
  assert.deepStrictEqual(pow3(g, r), [1n, 0n, 0n]);
  const th0 = [1n, 1n, 0n];
  const th1 = frob3(th0);
  const th2 = frob3(th1);
  const th = [th0, th1, th2];
  const Bmat = [
    [th0[0], th1[0], th2[0]],
    [th0[1], th1[1], th2[1]],
    [th0[2], th1[2], th2[2]],
  ];
  const Binv = inv3x3Big(Bmat, p);
  const toNormal = (x) => [0, 1, 2].map((u) => mod(Binv[u][0] * x[0] + Binv[u][1] * x[1] + Binv[u][2] * x[2], p));
  const toDual = (x) => [0, 1, 2].map((v) => tr3(mul3(th[v], x)));
  return { cIrr, add3, mul3, pow3, frob3, tr3, g, th, toNormal, toDual };
}

// 2-mul Good-Thomas (2 x 3) Winograd size-6 DFT over F_p (odd p, gamma of exact order 6).
// Optional `mulFp(x, y)` callback supports instrumented general F_p-multiplication counting.
function makeWinogradDft6(p, gamma, mulFp = (x, y) => mod(x * y, p)) {
  const omega3 = mod(gamma * gamma, p);
  const cW3Fwd = halfMod(omega3 - mod(omega3 * omega3, p), p);
  const cW3Inv = mod(-cW3Fwd, p);
  const dft3 = (x0, x1, x2, isInv) => {
    const s = mod(x1 + x2, p), diff = mod(x1 - x2, p);
    const t = mod(x0 - halfMod(s, p), p);
    const m = mulFp(isInv ? cW3Inv : cW3Fwd, diff);
    return [mod(x0 + s, p), mod(t + m, p), mod(t - m, p)];
  };
  return (v, isInv) => {
    const r0 = [mod(v[0] + v[3], p), mod(v[4] + v[1], p), mod(v[2] + v[5], p)];
    const r1 = [mod(v[0] - v[3], p), mod(v[4] - v[1], p), mod(v[2] - v[5], p)];
    const F0 = dft3(r0[0], r0[1], r0[2], !isInv);
    const F1 = dft3(r1[0], r1[1], r1[2], !isInv);
    return [F0[0], F1[1], F0[2], F1[0], F0[1], F1[2]];
  };
}

// Cyclic Rader-4 DFT of prime length 5 modulo Q (omega5 of order 5, r4 of order 4 in F_Q^*).
function makeCyclicRader5(Q, omega5, r4) {
  const inv4 = powMod(4n, Q - 2n, Q);
  const inv5 = powMod(5n, Q - 2n, Q);
  const r4Inv = powMod(r4, 3n, Q);
  const dft4 = (v, isInv) => {
    const rt = isInv ? r4Inv : r4;
    const out = [0n, 0n, 0n, 0n];
    for (let k = 0; k < 4; k++) {
      let s = 0n, rp = 1n;
      const rk = powMod(rt, BigInt(k), Q);
      for (let j = 0; j < 4; j++) { s = (s + v[j] * rp) % Q; rp = (rp * rk) % Q; }
      out[k] = isInv ? (s * inv4) % Q : s;
    }
    return out;
  };
  const gInv5 = [1, 3, 4, 2];
  const raderHFwd = dft4(gInv5.map((idx) => powMod(omega5, BigInt(idx), Q)), false);
  const raderHInv = dft4(gInv5.map((idx) => powMod(omega5, BigInt((5 - idx) % 5), Q)), false);
  return (vec, isInv = false) => {
    const Xh = dft4([vec[1], vec[2], vec[4], vec[3]], false);
    const Hh = isInv ? raderHInv : raderHFwd;
    const conv = dft4([0, 1, 2, 3].map((k) => (Xh[k] * Hh[k]) % Q), true);
    const out = [0n, 0n, 0n, 0n, 0n];
    out[0] = (vec[0] + vec[1] + vec[2] + vec[3] + vec[4]) % Q;
    for (let q = 0; q < 4; q++) out[gInv5[q]] = (vec[0] + conv[q]) % Q;
    return isInv ? out.map((v) => (v * inv5) % Q) : out;
  };
}

module.exports = {
  mod,
  halfMod,
  posMod,
  powMod,
  powModNum,
  gcd,
  lcm,
  distinctPrimeFactors,
  isqrt,
  bitLenFloat,
  isPrime64,
  exactTwoBaseCombGB,
  inv3x3Big,
  inv3x3Num,
  makeFp2,
  makeFp3Cubic,
  makeFp3Depressed,
  findPrimitiveRoot,
  findOrderRoot,
  makeRadix2NttBig,
  buildFp3NormalContext,
  makeWinogradDft6,
  makeCyclicRader5,
};
