#!/usr/bin/env node
'use strict';

/**
 * Facade & standalone runner for all algebraic identity, engine, bound,
 * and live blind DLP recovery verifications.
 *
 * Modular implementation lives in ./lib/:
 *   - ./lib/curves_data.js          (Table 2 curve corpus & Appendix A CRT prime sets)
 *   - ./lib/math.js                 (shared zero-dependency arithmetic, NTT & field helpers)
 *   - ./lib/verify_prelim.js        (Props. 2.1-2.3, Lemma 2.4, monogenic scaling audit)
 *   - ./lib/verify_engine.js        (Thms. 3.1-3.2, 3.5(1), 4.2, Props. 3.3, 3.6, Lemmas 3.8-3.9, Cor. 4.4, Rem. 4.5)
 *   - ./lib/verify_kummer.js        (Prop. 3.3 k=12 [p=7,1 mod 12] / k=24 Kummer eigenbasis & Lemma 3.9 Canon_Gal)
 *   - ./lib/verify_combinatorics.js (3-level Rader split, non-smooth prime-n folding, Rem. 3.4 partial-Frobenius, kappa!=kappa_bar, K_{1,1} audit, moments, odd-d Parseval, sentinel, lazy GEMM & Sec. 5 algebraic obstructions)
 *   - ./lib/verify_benchmarks.js    (live blind 42.23-bit k=3 [Zig-Zag & Thm. 4.3 Freeze-and-Stream] & 36.51-bit k=12 BLS12 full-stack DLP benchmarks)
 */

const {
  verifyProp21Orthogonality,
  verifyProp22MonogenicIndex,
  verifyProp23VarianceParseval,
  verifyLemma24GaussSums,
  verifyMonogenicScalingAudit,
} = require('./lib/verify_prelim');
const {
  verifyEngineAndRecovery,
  verifyExtendedEngineAndBounds,
} = require('./lib/verify_engine');
const {
  verifyMediumScaleBlindDLP,
  verifyLiveBlindBLS12,
} = require('./lib/verify_benchmarks');

if (require.main === module) {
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
}

module.exports = {
  verifyProp21Orthogonality,
  verifyProp22MonogenicIndex,
  verifyProp23VarianceParseval,
  verifyLemma24GaussSums,
  verifyEngineAndRecovery,
  verifyExtendedEngineAndBounds,
  verifyMonogenicScalingAudit,
  verifyMediumScaleBlindDLP,
  verifyLiveBlindBLS12,
};
