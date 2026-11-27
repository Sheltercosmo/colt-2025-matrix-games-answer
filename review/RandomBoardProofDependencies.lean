import MatrixGames.EquilibriumCertificates.RandomBoardLearningComplexity
import MatrixGames.EquilibriumCertificates.BoundedToleranceQueryCost
import MatrixGames.EquilibriumCertificates.TypicalGaussianLearnerCost
import Lean.Util.FoldConsts

open Lean Elab Command

/-- Follow constants in certificate proof terms until all requested ingredients
have been found. Imported declarations can be endpoints of the search. -/
private def checkProofPath (root : Name) (ingredients : List Name) : CommandElabM Unit := do
  let env ← getEnv
  let mut remaining := ingredients
  let mut pending := [root]
  let mut seen : Std.HashSet Name := {}
  while !remaining.isEmpty do
    let name :: rest := pending | throwError "{root} is missing proof dependencies: {remaining}"
    pending := rest
    if seen.contains name then continue
    seen := seen.insert name
    remaining := remaining.erase name
    let some idx := env.getModuleIdxFor? name | continue
    if (`MatrixGames.EquilibriumCertificates).isPrefixOf env.header.moduleNames[idx.toNat]! then
      let some decl := env.find? name | continue
      for dep in decl.getUsedConstantsAsSet do pending := dep :: pending

run_cmd do
  checkProofPath `GameUniqueness.EquilibriumCertificates.random_board_pointwise_complexity
    [`GameUniqueness.NearOptimalStrategy.vanishing_slack_energy,
     `GameUniqueness.EquilibriumCertificates.row_energy_certificate_bounds,
     `GameUniqueness.EquilibriumCertificates.precision_of_weight_cap]
  checkProofPath `GameUniqueness.EquilibriumCertificates.bounded_tolerance_energy
    [`GameUniqueness.EquilibriumCertificates.mix_optimum_security_energy,
     `GameUniqueness.NearOptimalStrategy.energy_concentration]
  checkProofPath `GameUniqueness.EquilibriumCertificates.bounded_tolerance_pointwise_complexity
    [`GameUniqueness.EquilibriumCertificates.bounded_tolerance_energy,
     `GameUniqueness.EquilibriumCertificates.row_energy_certificate_bounds,
     `GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.pointwise_envelope_lower]
  checkProofPath `GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Holdout.typical_gaussian_learning
    [`GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.typical_gaussian_board_lower,
     `GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Holdout.typical_gaussian_board_upper]
  logInfo "Verified the energy and precision inputs to the pointwise cost and both bounds for the common Gaussian learner."
