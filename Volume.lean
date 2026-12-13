import XyeorexaFormalization.VolumeSpec
import XyeorexaFormalization.ExactDual
import Lean.Util.CollectAxioms

/-! Theorem 2 review entry point. No full-library import and no dependence on later work. -/
open Xyeorexa

theorem volume_statement_matches : Theorem2 = VolumeSpec.target := rfl
theorem volume_checked : VolumeSpec.target := theorem2
theorem volume_closed_sharp : ∀ n, VolumeSpec.fixed n := fixed_mass
theorem volume_open_sharp : ∀ n, VolumeSpec.endpoint n := finite_endpoint

#print VolumeSpec.mass
#print VolumeSpec.positiveOnFinite
#print VolumeSpec.v
#print VolumeSpec.fixed
#print VolumeSpec.endpoint
#print VolumeSpec.target
#print axioms volume_statement_matches
#print axioms volume_checked
#print axioms volume_closed_sharp
#print axioms volume_open_sharp
#print axioms Xyeorexa.finite_dual_max
#print axioms Xyeorexa.critical_mass_zero

open Lean in
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for n in env.header.moduleNames, data in env.header.moduleData do
    unless (`XyeorexaFormalization).isPrefixOf n do continue
    logInfo m!"Volume module {n}"
    for c in data.constNames do
      for a in ← collectAxioms c do
        unless [`propext, `Classical.choice, `Quot.sound].contains a do
          throwError "Unexpected dependency {a} of {c}"
      count := count + 1
  for c in [`Xyeorexa.funk, `Xyeorexa.Nonvanishing, `Xyeorexa.SecondVariation,
            `Xyeorexa.full_reduction, `Xyeorexa.stationarity] do
    if env.contains c then throwError "Unwanted imported declaration {c}"
  unless count > 0 do throwError "Empty volume audit"
  logInfo m!"VOLUME AUDIT PASSED for {count} imported project declarations"
