# Real polynomial root queries

The executable decision procedure uses real-polynomial geometry from the accepted Forall (Astrio) submission to the LeanEval real closed field problem. The syntax and interpretation of integer ordered-ring formulas originate in the LeanEval benchmark. The source revision is `7650b121f37adc88b413f9fdffb52d951f13dff9` and the original accepted submission is `c1a049be4d9d780b73b1a2552ebb764e67497f49`. [Benchmark syntax at the pinned revision](https://github.com/astrio-labs/forall-lean-eval/blob/7650b121f37adc88b413f9fdffb52d951f13dff9/proofs/rcf_quantifier_elimination/ChallengeDeps.lean) · [Accepted proof at the pinned revision](https://github.com/astrio-labs/forall-lean-eval/blob/7650b121f37adc88b413f9fdffb52d951f13dff9/proofs/rcf_quantifier_elimination/Submission.lean)

| Upstream file | Git blob |
| --- | --- |
| `ChallengeDeps.lean` | `fc74cff4cd09b7de6d53b40bcde63901b61eb9bb` |
| `Submission.lean` | `04ccecff6cf4da23cc2c4a244cef16400ee1ac06` |

The Lean 4.19 port retains the sign interpolation identity, local index and reciprocity identities, and the existence of a root with a prescribed sign pattern. The port adapts polynomial library names and supplies the corresponding degree, sign, and limit arguments for this version of mathlib. The project constructs its own executable coefficient arithmetic, signed-remainder trees, sign projection, quantifier elimination, and compiler for rational policy constraints. The polynomial foundation and every subsequent correctness proof are included in the local kernel replay. [Ported mathematical foundation](../../matrix-games/MatrixGames/EquilibriumCertificates/RealPolynomialRootQueries.lean) · [Executable elimination](../../matrix-games/MatrixGames/EquilibriumCertificates/EffectiveQuantifierElimination.lean)

The upstream code and benchmark material are distributed under the Apache License, Version 2.0. [License](LICENSE) · [Upstream notices](NOTICE) · [Preferred citation](CITATION.cff)
