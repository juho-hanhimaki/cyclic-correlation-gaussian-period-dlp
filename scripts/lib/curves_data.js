'use strict';

/**
 * Static curve corpus (Table 2) and explicit CRT prime deployment sets (Appendix A)
 * shared by verify_curves_and_primes.js, reproduce_tables.js, and scripts/lib/*.js.
 */

const CURVES = [
  {
    id: 'cp3-240',
    k: 3,
    pMod12: 11n,
    p: 0xbaca1639f4241c52b76306849f4c38f5fdc91c3ca837de60c77b984ce283n,
    r: 0x2f785d58139ba7a7da292704123d69n,
    smoothFactors: [[2n, 3], [3n, 6], [179n, 1], [131063n, 1], [1776251n, 1]],
    cofactorPrime: true,
    optimalD: 3n ** 6n * 179n * 1776251n, // odd 2^{37.754}
    expectedIdealCbrt: 39.19,
    expectedOptDBits: 37.754,
  },
  {
    id: 'bls12-184',
    k: 12,
    pMod12: 7n,
    p: 0xb551a9c27acd335b8b8e94ab0bb5d9923dd44d82589c4fn,
    r: 0xa7e999cce302f6ff19cd85de7627b71n,
    smoothFactors: [[2n, 4], [3n, 1], [7n, 1], [13n, 1], [37n, 2], [59n, 1], [67n, 1], [1039n, 2], [5171n, 1], [465013n, 2], [488893n, 1]],
    cofactorPrime: false,
    optimalD: 16n * 3n * 7n * 13n * 37n * 59n * 67n * 1039n, // 2^{39.272}
    expectedIdealCbrt: 41.13,
    expectedOptDBits: 39.272,
  },
  {
    id: 'bn-128',
    k: 12,
    pMod12: 7n,
    p: 0x800035859fb80c906d94fd828a58b687n,
    r: 0x800035859fb80c8fb88fe477193955c1n,
    smoothFactors: [[2n, 6], [3n, 1], [5n, 1], [23n, 1], [37n, 1], [59n, 1], [3469n, 1], [12821227n, 1]],
    cofactorPrime: true,
    optimalD: 8n * 3n * 5n * 23n * 37n * 12821227n, // 2^{40.252}
    expectedIdealCbrt: 42.33,
    expectedOptDBits: 40.252,
  },
  {
    id: 'bls12-256',
    k: 12,
    pMod12: 7n,
    p: 0xe37b46f4f7d348d1dd4c71fc5b0f54ed7e62ce5f08bf6aa9341bb2dbc44ee2d3n,
    r: 0xc3527c06dcef95cfe3619d6fd4794b9933905316431n,
    smoothFactors: [[2n, 4], [3n, 3], [9001n, 1], [208111n, 1], [4937791n, 1], [16913489n, 1], [8220868982407n, 2]],
    cofactorPrime: false,
    optimalD: 8n * 3n * 9001n * 208111n * 4937791n, // 2^{57.623}
    expectedIdealCbrt: 57.20,
    expectedOptDBits: 57.623,
  },
  {
    id: 'bn254',
    k: 12,
    pMod12: 7n,
    p: 0x30644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd47n,
    r: 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001n,
    smoothFactors: [[2n, 28], [3n, 2], [13n, 1], [29n, 1], [983n, 1], [11003n, 1], [237073n, 1], [405928799n, 1], [1670836401704629n, 1]],
    cofactorPrime: true,
    optimalD: 8n * 9n * 983n * 237073n * 1670836401704629n, // 2^{84.535}
    expectedIdealCbrt: 84.53,
    expectedOptDBits: 84.535,
  },
  {
    id: 'bls12-381',
    k: 12,
    pMod12: 7n,
    p: 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaabn,
    r: 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001n,
    smoothFactors: [[2n, 32], [3n, 1], [11n, 1], [19n, 1], [10177n, 1], [125527n, 1], [859267n, 1], [906349n, 2], [2508409n, 1], [2529403n, 1], [52437899n, 1], [254760293n, 2]],
    cofactorPrime: false,
    optimalD: 4n * 3n * 19n * 2529403n * (254760293n ** 2n), // 2^{84.952}
    expectedIdealCbrt: 84.95,
    expectedOptDBits: 84.952,
  },
  {
    id: 'bls24-509',
    k: 24,
    pMod12: 1n,
    p: 0x17452a017cbdd682a502a1e13a9d671d27958eecd2c33c3a36c2ade221d9b956bea4f49b2b5ee7d7d72ad20065dcb2b8e9ca0015b5152c00000811e000000001n,
    r: 0x1126e414a831633d70af7cd00e285569ef5e4e2c86f03f25ae6c7e77eb5cf329b0f3a2b9dc60598af7558000020478000000001n,
    smoothFactors: [[2n, 39], [3n, 1], [5n, 4], [7n, 1], [97n, 1], [449n, 1], [593n, 4], [787n, 1], [4073n, 1], [12197n, 1], [16427n, 4], [46635959n, 4], [1062488957n, 1], [278842816601n, 1], [4570694701649n, 1]],
    cofactorPrime: false,
    optimalD: (1n << 36n) * 3n * 7n * (593n ** 3n) * 1062488957n * 278842816601n, // 2^{136.033}
    expectedIdealCbrt: 136.03,
    expectedOptDBits: 136.033,
  },
];

// Appendix A: All 30 explicit 62-bit CRT primes across 4 deployment splits
// All 3 GPU-HBM splits fit strictly inside < 10 GB total GPU HBM (6.21, 8.61, 9.21 GB: FFT + exact 2-base comb [unsigned on k=3, signed on even k]).
const APPENDIX_A_SETS = [
  {
    name: 'CP3-240 3-Level HBM Split (n1a=243, n1b=179 [Rader-384], P=2^22, 16P=67.1 MB)',
    curveId: 'cp3-240',
    k: 3n,
    n1a: 243n,
    n1b: 179n,
    n1: 243n * 179n,
    n2: 1776251n,
    P: 1n << 22n,
    raderLen: 384n, // 2^7 * 3 >= 2*178 - 1 = 355 (3-smooth padded Rader for prime 179)
    reqDivisor: 729n * 179n * (1n << 22n),
    d: 3n ** 6n * 179n * 1776251n,
    isHBM: true,
    pLimbs: 4,
    winBits: 20,
    signedComb: false,
    primes: [
      4611684070751993857n, 4611683523433070593n, 4611674766330298369n,
      4611659441400446977n, 4611649042340904961n, 4611647947703058433n,
      4611639190600286209n, 4611632075454283777n, 4611631528135360513n,
    ],
  },
  {
    name: 'CP3-240 Bailey 4-Step Split (n1=1, P=2^34*3^2)',
    curveId: 'cp3-240',
    k: 3n,
    n1a: 1n,
    n1b: 1n,
    n1: 1n,
    n2: 243n * 179n * 1776251n,
    P: (1n << 34n) * 9n,
    raderLen: 1n,
    reqDivisor: 9n * (1n << 34n),
    d: 3n ** 6n * 179n * 1776251n,
    isHBM: false,
    primes: [
      4611685125074190337n, 4611683578885963777n, 4611679249558929409n,
      4611678167227170817n, 4611676621038944257n, 4611671054761328641n,
      4611670436286038017n, 4611666416196648961n, 4611666106959003649n,
    ],
  },
  {
    name: 'BLS12-184 3-Level HBM Split (n1a=364 [Rader-6/12], n1b=37 [Rader-36], P=2^23, 16P=134.2 MB)',
    curveId: 'bls12-184',
    k: 12n,
    n1a: 364n,
    n1b: 37n,
    n1: 364n * 37n,
    n2: 59n * 67n * 1039n,
    P: 1n << 23n,
    raderLen: 36n, // covers 6, 12, and 36 for primes 7, 13, 37
    reqDivisor: 9n * 7n * 13n * 37n * (1n << 23n),
    d: 16n * 3n * 7n * 13n * 37n * 59n * 67n * 1039n,
    isHBM: true,
    pLimbs: 3,
    winBits: 22,
    signedComb: true,
    primes: [
      4611684238960361473n, 4611682205360455681n, 4611681951160467457n,
      4611678138160644097n, 4611677629760667649n, 4611675341960773633n,
      4611673816760844289n,
    ],
  },
  {
    name: 'BN-128 3-Level HBM Split (n1a=370 [Rader-36], n1b=23 [Rader-48], P=2^20*5^2, 16P=419.4 MB)',
    curveId: 'bn-128',
    k: 12n,
    n1a: 370n,
    n1b: 23n,
    n1: 370n * 23n,
    n2: 12821227n,
    P: (1n << 20n) * 25n,
    raderLen: 144n, // lcm(36, 48) = 144: exact cyclic Rader-36 on 37 AND 3-smooth padded Rader-48 on 23
    reqDivisor: 9n * 23n * 37n * 25n * (1n << 20n),
    d: 8n * 3n * 5n * 23n * 37n * 12821227n,
    isHBM: true,
    pLimbs: 2,
    winBits: 22,
    signedComb: true,
    primes: [
      4611683423984025601n, 4611680211566592001n, 4611679207686144001n,
      4611674991388262401n, 4611673585955635201n,
    ],
  },
];

// Appendix A (CPU L3-Resident Split): 8 verified 50-bit (< 2^50, 4q < 2^52) Harvey-lazy IFMA52 primes
// used by the live single-VM BLS12-184 solver (CAND_730B_P20: n1a=481=13*37, n1b=259=7*37, n2=488893, P=2^20).
const CPU_BLS184_SET = {
  name: 'BLS12-184 CPU-L3 CAND_730B_P20 Split (n1a=481 [Rader-12/36], n1b=259 [Rader-6/36], P=2^20, 16 MiB L3 pair)',
  curveId: 'bls12-184',
  k: 12n,
  n1a: 481n,
  n1b: 259n,
  n1: 481n * 259n,
  n2: 488893n,
  P: 1n << 20n,
  raderLen: 36n, // covers cyclic Rader-6 (7), Rader-12 (13), and Rader-36 (37)
  d: 12n * 481n * 259n * 488893n,
  primes: [
    1111012823531521n, 1100431749021697n, 1096904724185089n, 1091026349457409n,
    1072215550328833n, 1071039875383297n, 1059283125927937n, 1046350701527041n,
  ],
};

module.exports = { CURVES, APPENDIX_A_SETS, CPU_BLS184_SET };
