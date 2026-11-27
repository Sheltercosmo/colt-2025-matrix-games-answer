# Equilibrium certificates from noisy payoffs

This guide connects the results of *Equilibrium Certificates and the Price of Confidence in Noisy Matrix Games* to their proofs. The reader’s edition introduces the experiment and its applications. The technical proofs derive the bounds and give a concordance of 70 public declaration references, including the 52 references from the first technical edition. [Reader’s edition](../paper/equilibrium-certificates-and-the-price-of-confidence.pdf) · [Technical proofs](../paper/technical-proofs.pdf) · [Technical concordance](../review/technical-proof-theorems.tsv) · [Reader’s theorem map](../review/certificate-paper-theorems.tsv)

Three shorter arguments are worth reading alongside their formal statements.

- An inverse-square weighting of the rowwise likelihood penalties lets the proof apply Jensen’s inequality after summing over deviations. The operational lower bound uses this lemma in the augmented row experiment. [Weighted posterior sum](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/PosteriorHitAggregation.lean) · [Application to the sampled game](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/PosteriorReportRisk.lean)
- For additive payoffs, summing the squared mass outside a largest-weight coordinate gives a factor-two precision bound. The uniform binary example attains equality. [Inequality and sharpness](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/AdditivePayoffCertificate.lean)
- In the two-by-two weak-confidence problem, four explicit cutoffs determine the radius. The formal statement handles zero boundary weights and zero interaction. [Four-radical formula](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/BinaryProfileReduction.lean)

For the exact worst-case high-confidence coefficient, the technical paper obtains a product allocation by differentiating a concave regularizer at an interior saddle. The Lean proof derives the same coefficient from a clipped monotone best-response term. [Extremal product allocation](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/UniversalDesignCharacteristic.lean)

## The experiment

A learner chooses one entry of a real matrix after seeing the previous observations. The law at each cell is fixed, the draws are independent, and the observation noise has known sub-Gaussian variance proxy $`\eta^2>0`$. The learner may use private randomness. For a recommendation $`x=(p,q)`$, write $`u=p^\top A q`$. The recommendation is an $`\epsilon`$-equilibrium if every row deviation satisfies $`(Aq)_i-u\le\epsilon`$ and every column deviation satisfies $`u-(p^\top A)_j\le\epsilon`$. Global correctness requires almost-sure termination and error probability at most $`\delta`$ at every matrix under every admissible choice of observation laws. [Experiment and operational definitions](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/AdaptiveExperiment.lean)

For a globally correct learner $`\Pi`$, let $`T_\Pi(A)`$ be its worst expected query count over admissible laws with mean matrix $`A`$. The pointwise optimum is $`T_\delta^*(A)=\inf_\Pi T_\Pi(A)`$. The competitive ratio is $`R=\inf_\Pi\sup_A T_\Pi(A)/T_\delta^*(A)`$. In the first expression the optimizing learner can depend on which matrix is being evaluated. In the second, a single learner faces every matrix. This distinction is essential to interpreting the answer to Maiti’s open question. [Competitive cost](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/CompetitiveCost.lean) · [COLT 2025 open problem](https://proceedings.mlr.press/v291/maiti25b.html)

## What makes a recommendation cheap to certify?

Let $`P,Q`$ be the supports of $`p,q`$. Write $`s_i=\epsilon+u-(Aq)_i`$ and $`t_j=\epsilon-u+(p^\top A)_j`$. Call $`x`$ strict if these slacks are positive for every nonzero deviation. Its two costs are

```math
K_x=m|P|+n|Q|-|P||Q|,\qquad
H_x=\eta^2\left(\sum_{i:p_i<1}\frac{(1-p_i)^2}{s_i^2}
                 +\sum_{j:q_j<1}\frac{(1-q_j)^2}{t_j^2}\right).
```

The first counts cells exposed by the recommendation. In the second, increasing every entry of row $`i`$ by one unit increases its deviation gain by $`1-p_i`$. Lowering column $`j`$ has the corresponding effect $`1-q_j`$. A recommendation with large slacks can therefore require little statistical precision even when many entries are involved. Under Gaussian feedback, the distance to failure along a fixed deviation is the weighted distance to a half-space. Optimizing the allocation gives a design cost between $`H_x`$ and $`8H_x`$. [Exact projection](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/GaussianProjection.lean) · [Design comparison](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/UnilateralDesign.lean)

For $`n,m\ge2`$, $`\epsilon,\eta>0`$ and $`0<\delta\le1/10`$, write $`L=\log(1/\delta)`$. The theorem gives

```math
T_\delta^*(A)\asymp\inf_{x\ \mathrm{strict}}(K_x+L H_x)
=\min_{a,b}\{ma+nb-ab+L h_{a,b}(A)\},
```

where $`h_{a,b}`$ is the infimum of $`H_x`$ over strict pairs with at most $`a`$ positive row weights and $`b`$ positive column weights. An empty infimum is infinite. The upper bound checks a named pair and invokes a uniformly correct fallback when the test fails. For the lower bound, a learner can choose both its answer and its stopping time from the same observations. The proof extracts a single output of this learner whose support cost and precision cost are simultaneously small. A change of measure at the stopped Gaussian record controls the evidence for many possible deviations. [Main theorem](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/PointwiseCertificateTheorem.lean) · [Support envelope](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/SupportEnvelope.lean) · [Extraction](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/UnitCertificateLowerBound.lean) · [Stopped likelihood and entropy](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/StoppedMixtureEntropy.lean)

The envelope has at most $`nm`$ affine pieces. One family of $`(k^2+1)\times k`$ matrices has pointwise cost of order $`\min\{k^2 L,k^3+kL\}`$ for $`k\ge8`$ and $`L\ge4`$. A pure column is economical at modest confidence, while spreading the column weights permits cheaper verification at higher confidence. The explicit formula excludes a universally accurate single affine law even when its two coefficients may depend on the matrix. At fixed $`A`$ the limit $`T_\delta^*(A)/\log(1/\delta)`$ nevertheless exists as $`\delta\downarrow0`$ and equals an optimal Gaussian experimental-design value. [Switching example](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/ConfidenceSwitch.lean) · [Exact leading coefficient](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/SharpPointwiseLimit.lean)

## How much must a common learner discover?

For $`n,m\ge3`$, an explicit family has pointwise cost $`\Theta(n+m)`$ at each member and optimal worst-case cost $`\Theta(nm)`$ for one globally correct learner at $`0<\delta\le1/10`$. The identity of a hidden row determines a cheap certificate. The lower bound already holds under noiseless observations. For the upper bound the family’s payoff gaps permit one rectangular learner, run at a stronger internal confidence level, to finish within the stated order on every member and under every admissible noise law. [Matching bounds on the same family](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/PlantedFamilyQueryCost.lean)

| Regime | Formal result |
| --- | --- |
| Rectangular games | The competitive ratio is at least a universal multiple of $`\min(n,m)`$ at every $`0<\delta<1`$. Once $`L`$ exceeds an explicit dimension- and scale-dependent threshold, a common learner attains that order on all matrices. [Discovery lower bound](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/AllConfidenceDiscovery.lean) · [Matching upper bound](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/RectangularCompetitiveUpper.lean) |
| Two actions per player | For $`\delta\le1/10`$, the optimal competitive ratio has order $`1+\log(2+\log(2+\eta^2/\epsilon^2))/L`$. A largest cube of nearby payoff matrices admitting a common answer provides a pointwise lower bound. [Two-action adaptation](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/TwoActionAdaptation.lean) · [Common-answer radius](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/CommonAnswerRadius.lean) |
| Minimax expected cost | With fixed shorter dimension $`s=\min(n,m)\ge2`$, the minimax cost has order $`(1-\delta)nm+(n+m)(\eta^2/\epsilon^2)L`$ over the full confidence range. The upper constant can depend on $`s`$. A fresh-sample validation test accepts a candidate with duality gap at most $`\epsilon/4`$ and rejects an invalid candidate, each with its stated confidence guarantee. [All-confidence minimax theorem](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/ShortSideAllConfidences.lean) · [Validator](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/ValidationByDualityGap.lean) |
| Small success probability | The flat matrix attains the worst pointwise order for every $`0<\delta<1`$ with dimension-dependent comparison constants. In a two-by-two game at sufficiently small success probability, a computable profile of the four entries gives matching pointwise bounds with universal constants. [Worst pointwise cost](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/AllConfidencePointwiseEnvelope.lean) · [Two-by-two profile](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/BinaryRareSuccessTheorem.lean) |

## Computing the pointwise cost and the price of adaptation

For a nonempty finite matrix, positive rational $`\epsilon,\eta`$, rational $`0<\delta<1`$, and requested rational width $`\rho>0`$, `rationalCostInterval` returns rational endpoints enclosing $`T_\delta^*(A)`$ when the entries are rational. `realCostInterval` accepts a function that approximates each real entry within $`1/(j+1)`$ at index $`j`$. Lean proves that both intervals have width at most $`\rho`$. The proof controls approximation of the observation laws, stopping rules, strategy reports and all real alternative matrices. It provides an executable real quantifier-elimination procedure for the resulting finite tests. These are termination and accuracy guarantees. The number of arithmetic operations can be large. [Interval algorithms](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/ComputingPointwiseQueryCost.lean) · [Finite noise approximation](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/EffectiveSubgaussianNoiseNet.lean) · [Decision procedure](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/EffectiveQuantifierElimination.lean) · [Polynomial proof provenance](../proofs/third-party/real-root-queries/README.md)

Formula (F1) gives another approximation to the same optimum. It prices a finite list of alternative environments against a target prior by backward induction. The allowed list length follows from the desired accuracy. For rational target entries and rational public parameters, `boundedPriorTest` returns true exactly when the resulting supremum is at most the given nonnegative rational price. [Finite-prior formula](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/BoundedPriorApproximation.lean) · [Exact price test](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/BoundedPriorThresholdAlgorithm.lean) · [Executable examples](../review/RationalExperimentExamples.lean)

For $`n,m\ge2`$ and rational parameters a finite optimization computes a local price $`F_a`$. At $`0<a\le1/100`$ it satisfies

```math
F_a-3a\le R\le F_a+\frac{nm}{t_0}+2a,\qquad
t_0=(1-\delta)\max(\lfloor n/2\rfloor,\lfloor m/2\rfloor).
```

One matrix-independent learner achieves the upper bound. Its local policy is selected from the initial scan and has computable coordinate approximations. At $`a=1/100`$ and $`\delta\le1/2`$, $`R`$ has order $`\max\{\min(n,m),F_a\}`$ with universal constants. There is also an exact representation of $`R`$ for every real positive noise proxy and $`0<\delta<1`$ as a limit of finite-prior values. Each level retains a supremum over lists of unbounded finite length. [Computing the local price](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/ComputableAdaptationProfile.lean) · [Common learner](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/ComputedAdaptationLearner.lean) · [Bounds on its expected cost](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/CertifiedLearnerBudget.lean) · [Exact limit for the competitive ratio](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/PhysicalCompetitivePriorLimit.lean)

## Applications to random and structured matrices

Suppose the entries of a square board are independent draws from a fixed symmetric law of positive finite variance, and $`\epsilon_n\sqrt n\to0`$. With probability tending to one, its pointwise cost has order $`n^2+\eta^2 nL/\epsilon_n^2`$ simultaneously for all $`0<\delta\le1/10`$. This includes fair signs and symmetric countable atomic laws. For Gaussian boards and Gaussian observations, fixing confidence changes the typical cost for a common learner to order $`\eta^2 n\log(n)/\epsilon_n^2`$. The probability here is over the board, and the expected sample count is conditional on the board. [Pointwise random-board theorem](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/RandomBoardLearningComplexity.lean) · [Typical Gaussian learning cost](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/TypicalGaussianLearnerCost.lean)

Additive payoff matrices admit an explicit gap formula including ties. On matrices of rank $`r`$, a candidate near the optimum precision cost can be compressed to at most $`r+2`$ positive weights on each side while increasing that cost by at most a factor of four. [Additive matrices](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/AdditivePayoffCertificate.lean) · [Rank-compressed certificates](../proofs/matrix-games/MatrixGames/EquilibriumCertificates/RankCompressedCertificates.lean)

## Verification

Run `python verify.py --fetch` at the repository root to build the pinned project and replay the local declarations. The audit allows the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. The proposition index includes supporting, private and generated declarations. The manuscript theorem map identifies the public results used in the paper. [Public import](../proofs/matrix-games/MatrixGames/EquilibriumCertificates.lean) · [Download the full proposition index (TSV)](https://raw.githubusercontent.com/Sheltercosmo/colt-2025-matrix-games-answer/main/verification/matrix-games/theorem-statements.tsv) · [Axiom audit](../verification/matrix-games/axiom-audit.log) · [Kernel replay](../verification/matrix-games/kernel-replay.log)
