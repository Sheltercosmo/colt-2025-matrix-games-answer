import MatrixGames.EquilibriumCertificates.PointwiseCertificateTheorem
import Lean.Util.FoldConsts

open Lean Elab Command

-- Trace proof terms from the operational lower bound. Its imports expose
-- both the old and new posterior inequalities.
run_cmd do
  let env ← getEnv
  let root := `GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.pointwise_envelope_lower
  let aggregation := `GameUniqueness.EquilibriumCertificates.PosteriorAggregation.interval_posterior_aggregation
  let trimming := `GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.trimmed_row_report_risk
  let mut seen : Std.HashSet Name := {}
  let mut pending := [root]
  repeat
    let name :: rest := pending | break
    pending := rest
    if seen.contains name then continue
    seen := seen.insert name
    if name == trimming then throwError "The lower bound still invokes the row-trimming theorem."
    let some decl := env.find? name | continue
    let some idx := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[idx.toNat]!
    if (`MatrixGames.EquilibriumCertificates).isPrefixOf modName then
      for dep in decl.getUsedConstantsAsSet do pending := dep :: pending
  unless seen.contains aggregation do throwError "The lower bound does not use posterior aggregation."
  logInfo "Verified the posterior aggregation dependency of the operational pointwise lower bound."
