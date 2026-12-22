#!/usr/bin/env node
'use strict';

/**
 * Master verification runner for:
 *   "Multiplicative-Shift Cyclic Correlation and Bipartite Fourier Grids
 *    for Pairing Target-Group Discrete Logarithms"
 *
 * Zero external dependencies — requires only Node.js >= 18.
 */

const {
  verifyProp21Orthogonality,
  verifyProp22MonogenicIndex,
  verifyProp23VarianceParseval,
  verifyLemma24GaussSums,
  verifyEngineAndRecovery,
  verifyExtendedEngineAndBounds,
  verifyMonogenicScalingAudit,
  verifyMediumScaleBlindDLP,
  verifyLiveBlindBLS12,
} = require('./verify_algebra_and_recovery');
const { verifyCurvesAndPrimes } = require('./verify_curves_and_primes');
const { reproduceTable3, auditDiscreteUnconditionalDivisors, reproduceTable4, verifyLiveBLS184Constants } = require('./reproduce_tables');

const t0 = Date.now();

console.log('========================================================================');
console.log('  Multiplicative-Shift Cyclic-Correlation DLP — Full Verification Suite');
console.log('========================================================================\n');

console.log('=== 1. ALGEBRAIC IDENTITIES & END-TO-END KEY RECOVERY VERIFICATION ===');
verifyProp21Orthogonality();
verifyProp22MonogenicIndex();
verifyProp23VarianceParseval();
verifyLemma24GaussSums();
verifyEngineAndRecovery();
verifyExtendedEngineAndBounds();
verifyMonogenicScalingAudit();
verifyMediumScaleBlindDLP();
verifyLiveBlindBLS12();
console.log('ALL ALGEBRA & RECOVERY CHECKS PASSED.\n');

verifyCurvesAndPrimes();
const contBench = reproduceTable3();
auditDiscreteUnconditionalDivisors(contBench);
reproduceTable4();
verifyLiveBLS184Constants();

console.log('========================================================================');
console.log(`  ALL CHECKS PASSED WITH 0 ERRORS in ${((Date.now() - t0) / 1000).toFixed(2)} s.`);
console.log('========================================================================');
