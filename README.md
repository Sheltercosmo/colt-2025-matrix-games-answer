# An answer to the COLT 2025 open question on noisy matrix games

**Equilibrium Certificates and the Price of Confidence in Noisy Matrix Games**  
Haokun Zhou

[Reader’s edition (results 1–6 by page 9, 28-page PDF)](paper/equilibrium-certificates-and-the-price-of-confidence.pdf) · [Technical proofs and guide to Lean (27-page PDF)](paper/technical-proofs.pdf) · [Technical LaTeX source](paper/technical-proofs.tex) · [Definition audit](docs/definition-audit.md) · [Proof guide](docs/equilibrium-certificates-verification.md) · [Technical theorem map](review/technical-proof-theorems.tsv)

How many noisy payoff observations does it take to find an approximate Nash equilibrium of a given zero-sum game? Arnab Maiti posed this question at COLT 2025. The paper answers it for the pointwise optimum and measures the additional cost of using one learner across unknown games. [Original open problem, PMLR 291](https://proceedings.mlr.press/v291/maiti25b.html)

## The pointwise answer

One query reveals a fresh observation of a chosen entry of a real $`n\times m`$ matrix $`A`$. Each cell has a fixed law with its entry as mean and known sub-Gaussian variance proxy $`\eta^2`$. All draws are independent. A learner must stop almost surely and return an $`\epsilon`$-equilibrium with probability at least $`1-\delta`$ on every matrix and every admissible choice of laws. At a fixed $`A`$, take each learner’s worst expected query count over all admissible cell laws at $`A`$. The infimum of these costs over globally correct learners is $`T_\delta^*(A)`$.

For $`n,m\ge2`$, positive $`\epsilon,\eta`$, and $`0<\delta\le 1/10`$, the paper proves, up to universal constants,

```math
T_\delta^*(A)\asymp
\min_{1\le a\le n,\;1\le b\le m}
\left\{ma+nb-ab+h_{a,b}(A)\log(1/\delta)\right\}.
```

A recommendation using $`a`$ rows and $`b`$ columns exposes $`ma+nb-ab`$ distinct cells to unilateral deviations. The slope $`h_{a,b}(A)`$ is the infimum of the precision cost among strict recommendations within those support sizes. It depends on how far each deviation is from violating the requested accuracy. The most economical recommendation can change as confidence increases. In an explicit family indexed by $`k\ge8`$, with $`L=\log(1/\delta)\ge4`$, the cost has order $`\min\{k^2L,k^3+kL\}`$. This rules out a single instance-dependent intercept and slope that fit all confidence levels and dimensions within universal factors. [Certificate theorem](proofs/matrix-games/MatrixGames/EquilibriumCertificates/PointwiseCertificateTheorem.lean) · [Support envelope](proofs/matrix-games/MatrixGames/EquilibriumCertificates/SupportEnvelope.lean) · [Counterexample](proofs/matrix-games/MatrixGames/EquilibriumCertificates/ConfidenceSwitch.lean)

The converse sums the posterior probabilities of profitable deviations over all rows using their inverse squared margins as weights. For additive payoffs, a deterministic inequality gives a sharp factor of two for the precision term. On the flat two-by-two game the uniform strategy pair costs exactly half as much in precision as a pure saddle. [Posterior proof](proofs/matrix-games/MatrixGames/EquilibriumCertificates/PosteriorReportRisk.lean) · [Sharp additive comparison and equality case](proofs/matrix-games/MatrixGames/EquilibriumCertificates/AdditivePayoffCertificate.lean)

## The price of finding the certificate

The pointwise infimum optimizes the choice of globally correct learner separately at each matrix. What can one learner achieve across a whole family? For $`n,m\ge3`$ and $`0<\delta\le1/10`$, an explicit family with a hidden row has pointwise cost $`\Theta(n+m)`$ at each member. The optimal worst-case cost of one globally correct learner on that same family is $`\Theta(nm)`$. The proof gives both a search lower bound and one learner attaining the upper bound. [Hidden-row theorem](proofs/matrix-games/MatrixGames/EquilibriumCertificates/PlantedFamilyQueryCost.lean)

At every rational confidence level $`0<\delta<1`$, a verified program encloses $`T_\delta^*(A)`$ in a rational interval of any prescribed positive rational width, given positive rational $`\epsilon,\eta`$ and certified rational approximations to the entries of $`A`$. For common learners the paper gives an exact limit formula for the optimal worst-case competitive ratio. Each level takes a supremum over finite priors of unrestricted support size. [Certified pointwise computation](proofs/matrix-games/MatrixGames/EquilibriumCertificates/ComputingPointwiseQueryCost.lean) · [Competitive limit](proofs/matrix-games/MatrixGames/EquilibriumCertificates/PhysicalCompetitivePriorLimit.lean)

## Algorithms for a supplied matrix and an unknown game

For a **supplied matrix**, the following command computes an exact rational bracket on the certificate objective in one pass over the entries. It evaluates the worked example from Appendix D. Pass a JSON file with fields `matrix`, `epsilon`, `eta` and `price` to use other data. The upper and lower numbers bound the support-plus-precision objective. The pointwise theorem relates that objective to expected query cost up to universal constants.

~~~sh
python examples/certificate_bounds.py
~~~

For an **unknown game**, pass a sampling function to `learn`. It proposes a pair from the first row and column, validates its pure deviations on fresh samples, and interleaves a uniform solver for games that require mixed strategies. Here is a reproducible example with noiseless observations, which satisfy the stated unit sub-Gaussian bound.

~~~python
from fractions import Fraction
from examples.anchored_equilibrium import learn

payoffs = [[5, 13], [-3, 5]]
answer = learn(2, 2, lambda i, j: payoffs[i][j],
               epsilon=1, eta=1, delta=Fraction(1, 10))
print(answer.row, answer.column, answer.route, answer.queries)
~~~

If every entry differs from its first-row-plus-first-column additive approximation by at most one eighth of the tolerance, this one learner achieves the gap-dependent cost in Appendix D. With sufficient confidence it matches the pointwise optimum up to universal constants across this entire class. For any finite list of matrices, Theorem 12 gives an exact test for whether one learner can meet all proposed budgets to arbitrary slack. Every prior on the list must admit a globally correct learner whose weighted mean cost is at most the weighted budget, to arbitrary slack. Appendix D proves the sampling guarantee; Lean verifies the finite-family criterion and the elimination and validation inequalities. Efficiently constructing a learner with a sharp instance-by-instance cost profile on general matrices remains open. [Sampling algorithm](examples/anchored_equilibrium.py) · [Rational certificate bounds](examples/certificate_bounds.py) · [Formal perturbation bounds](proofs/matrix-games/MatrixGames/EquilibriumCertificates/NearAdditiveCertificates.lean) · [Joint budget theorem](proofs/matrix-games/MatrixGames/EquilibriumCertificates/FiniteFamilyBudgets.lean)

The exact interval algorithm in Theorem 10 addresses a separate computational question. It takes a rational or Cauchy-named board and encloses the operational optimum to a prescribed accuracy using finite trees and quantifier elimination. The theorem establishes computability and supplies no polynomial-time bound.

## Reproduce the proofs

From the repository root, with Python 3 and the Elan toolchain manager installed, run

~~~sh
python verify.py --fetch
~~~

The verifier builds the pinned Lean 4.19.0 project, audits transitive axioms, replays the local declarations in a fresh kernel environment, and checks the exported propositions against the released index. The full replay covers 8,011 theorem declarations in 633 source modules, including supporting, private and generated declarations. The technical concordance maps 35 results and proof steps to 81 public declaration references. The technical PDF links 26 proof steps and definitions to their exact lines in the pinned Lean sources. Two checks trace the posterior summation argument, the use of strategy energy in the pointwise bound, and the two sides of the Gaussian discovery bound. [Technical concordance](review/technical-proof-theorems.tsv) · [Posterior proof dependencies](review/PosteriorProofDependencies.lean) · [Random-board proof dependencies](review/RandomBoardProofDependencies.lean) · [Download the full proposition index (TSV)](https://raw.githubusercontent.com/Sheltercosmo/colt-2025-matrix-games-answer/main/verification/matrix-games/theorem-statements.tsv) · [Axiom audit](verification/matrix-games/axiom-audit.log) · [Kernel replay](verification/matrix-games/kernel-replay.log)
