import XyeorexaFormalization
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
/-! Verification entry point. Run after building the library. This file is never imported by a proof. -/

example : Xyeorexa.SphereComparison := Xyeorexa.montina_of_theorem3
example : Xyeorexa.TwoSet 0 := Xyeorexa.twoSet_two
example : Xyeorexa.Montina 1 := Xyeorexa.montina_two
example : ∀ n, Xyeorexa.SharpPair n := Xyeorexa.sharp_pair

#print axioms Xyeorexa.ray_eq_iff
#print axioms Xyeorexa.basis_orbit_law
#print axioms Xyeorexa.twoSet_two
#print axioms Xyeorexa.sphere_frame_bound
#print axioms Xyeorexa.sphere_upper_of_twoSet
#print axioms Xyeorexa.cap_distribution
#print axioms Xyeorexa.sharp_pair
#print axioms Xyeorexa.sharp_pair_roots
#print axioms Xyeorexa.montina_one
#print axioms Xyeorexa.montina_two
#print axioms Xyeorexa.montina_of_theorem3
#print axioms Xyeorexa.funk_compact_of_square
#print axioms Xyeorexa.compact_region
#print axioms Xyeorexa.maximum_of_violation
#print axioms Xyeorexa.tilt_strict
#print axioms Xyeorexa.sharp_moment
#print axioms Xyeorexa.sharp_moment_equality
#print axioms Xyeorexa.twoSet_reduction
#print axioms Xyeorexa.rigidity_reduction
#print axioms Xyeorexa.Cell.full_product_bound
#print axioms Xyeorexa.Cell.full_product_bound_sharp
#print axioms Xyeorexa.Cell.normalized_endpoint_product
#print axioms Xyeorexa.Cell.normalized_endpoint_product_sharp
#print axioms Xyeorexa.Ellipsoid.stretch_map
#print axioms Xyeorexa.Ellipsoid.section_volume
#print axioms Xyeorexa.Ellipsoid.fixed_mass_geometry
#print axioms Xyeorexa.Ellipsoid.finite_positive_geometry

example : ∀ n, Xyeorexa.Stationarity n := Xyeorexa.stationarity
example : Xyeorexa.Theorem2 := Xyeorexa.theorem2
example : ∀ n, Xyeorexa.FixedMass n := Xyeorexa.fixed_mass
example : ∀ n, Xyeorexa.FiniteEndpoint n := Xyeorexa.finite_endpoint

#check Xyeorexa.theorem2
#check Xyeorexa.twoSet_reduction
#check Xyeorexa.interior_rigidity
#check Xyeorexa.full_reduction
#check Xyeorexa.stationarity
#check Xyeorexa.montina_of_theorem3
#print axioms Xyeorexa.Exclusion.finite_functional
#print axioms Xyeorexa.Cell.commonMass_eq_sInf_finite_subsets
#print axioms Xyeorexa.hermitian_representation
#print axioms Xyeorexa.cap_quadratic
#print axioms Xyeorexa.finite_sdp
#print axioms Xyeorexa.Ellipsoid.compact_positive
#print axioms Xyeorexa.Ellipsoid.compact_endpoint
#print axioms Xyeorexa.fixed_mass
#print axioms Xyeorexa.finite_endpoint
#print axioms Xyeorexa.theorem2
#check Xyeorexa.finite_dual_max
#check Xyeorexa.critical_mass_zero
#print axioms Xyeorexa.finite_dual_max
#print axioms Xyeorexa.critical_mass_zero
#print axioms Xyeorexa.HermitianAlgebra.centeredPair_sandwich
#print axioms Xyeorexa.HermitianAlgebra.reconstruct_of_sandwich
#print axioms Xyeorexa.HermitianAlgebra.gen_traceless
#print axioms Xyeorexa.HermitianAlgebra.explicit_positive
#print axioms Xyeorexa.HermitianAlgebra.explicit_contraction
#print axioms Xyeorexa.HermitianAlgebra.explicit_integral
#print axioms Xyeorexa.ray_jacobian
#print axioms Xyeorexa.gram_law
#print axioms Xyeorexa.gram_lift
#print axioms Xyeorexa.pair_quasi
#print axioms Xyeorexa.pair_zero_image
#print axioms Xyeorexa.first_variation
#print axioms Xyeorexa.stationarity
#print axioms Xyeorexa.interior_rigidity
#print axioms Xyeorexa.full_reduction

open Lean in
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let mut localNames : NameSet := {}
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`XyeorexaFormalization).isPrefixOf name then
      for c in data.constNames do localNames := localNames.insert c
  let mut seen : NameSet := {}
  let mut pending : List Name := [``Xyeorexa.theorem2]
  while !pending.isEmpty do
    let c := pending.head!
    pending := pending.tail!
    if seen.contains c then continue
    seen := seen.insert c
    let some info := env.find? c | throwError "Cannot inspect {c}"
    for d in info.getUsedConstantsAsSet do
      if localNames.contains d then pending := d :: pending
  for c in [``Xyeorexa.TwoSet, ``Xyeorexa.Theorem3, ``Xyeorexa.Montina,
            ``Xyeorexa.Nonvanishing, ``Xyeorexa.SecondVariation, ``Xyeorexa.Stationarity,
            ``Xyeorexa.funk, ``Xyeorexa.Rigidity] do
    if seen.contains c then throwError "Unexpected dependence of Theorem 2 on {c}"
  for c in [``Xyeorexa.cap_quadratic, ``Xyeorexa.hermitian_representation,
            ``Xyeorexa.Exclusion.finite_functional, ``Xyeorexa.Theorem2] do
    unless seen.contains c do throwError "Missing expected dependency {c}"
  logInfo m!"THEOREM 2 DEPENDENCY CHECK PASSED for {seen.toList.length} project declarations"

open Lean in
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut modules : Nat := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    unless (`XyeorexaFormalization).isPrefixOf name do continue
    modules := modules + 1
    logInfo m!"Auditing module {name}"
    for c in data.constNames do
      let ax ← collectAxioms c
      for a in ax do
        unless allowed.contains a do throwError "Unexpected dependency {a} in {c}"
      count := count + 1
  unless count > 0 do throwError "No project declarations found"
  logInfo m!"AXIOM AUDIT PASSED for {count} declarations in {modules} modules"

#print axioms Xyeorexa.fiber_law
#print axioms Xyeorexa.rho_density
#print axioms Xyeorexa.funk_sq_pairing
#print axioms Xyeorexa.twoStep_density
#print axioms Xyeorexa.square_cutoff_error
#print axioms Xyeorexa.square_compact
#print axioms Xyeorexa.incidence_compact
#print axioms Xyeorexa.axial_nonconstant
#print axioms Xyeorexa.HermitianAlgebra.volume_image_derivs
#print axioms Xyeorexa.HermitianAlgebra.contact_psd
#print axioms Xyeorexa.HermitianAlgebra.negHessian_contract
#print axioms Xyeorexa.HermitianAlgebra.grad_axis
#print axioms Xyeorexa.HermitianAlgebra.evaluation
#print axioms Xyeorexa.second_variation
#print axioms Xyeorexa.reduction_nonvanishing
#check Xyeorexa.reduction_nonvanishing

example : Xyeorexa.Theorem3 ↔ DoubleCapSpec.twoSets := Xyeorexa.double_cap_comparison
example : Xyeorexa.MontinaConjecture → DoubleCapSpec.sphere := Xyeorexa.sphere_comparison
#print axioms Xyeorexa.double_cap_comparison
#print axioms Xyeorexa.sphere_comparison
#print axioms Xyeorexa.dimension_three_not_L2
#print axioms Xyeorexa.massFn_apply
#print axioms Xyeorexa.Orders.derivative
#print axioms Xyeorexa.Orders.raise_moving
#print axioms Xyeorexa.Orders.mean_order
#print axioms Xyeorexa.linearGain_mean
#print axioms Xyeorexa.contact_order
#print axioms Xyeorexa.along_gain
#print axioms Xyeorexa.area_not_flat

example : ∀ j, Xyeorexa.Nonvanishing (j+1) := fun j => Xyeorexa.nonvanishing (Nat.succ_pos j)
example : Xyeorexa.FullProjectiveClaim ∧ Xyeorexa.MontinaConjecture := Xyeorexa.projective_and_montina
example : Xyeorexa.Theorem3 := Xyeorexa.theorem3
example : ∀ j, Xyeorexa.Rigidity j := Xyeorexa.rigidity
example : Xyeorexa.MontinaConjecture := Xyeorexa.montina
example : DoubleCapSpec.twoSets := Xyeorexa.theorem3_direct
example : DoubleCapSpec.sphere := Xyeorexa.montina_original

#check Xyeorexa.nonvanishing
#check Xyeorexa.projective_and_montina
#check Xyeorexa.theorem3
#check Xyeorexa.rigidity
#check Xyeorexa.montina
#check Xyeorexa.theorem3_direct
#check Xyeorexa.montina_original
#print axioms Xyeorexa.massFn_analytic
#print axioms Xyeorexa.HermitianAlgebra.tangent_decomposition
#print axioms Xyeorexa.HermitianAlgebra.tracelessHermitian_eq_direction
#print axioms Xyeorexa.HermitianAlgebra.firstMass_vanish
#print axioms Xyeorexa.moment_order
#print axioms Xyeorexa.nonvanishing
#print axioms Xyeorexa.projective_and_montina
#print axioms Xyeorexa.theorem3
#print axioms Xyeorexa.rigidity
#print axioms Xyeorexa.montina
#print axioms Xyeorexa.theorem3_direct
#print axioms Xyeorexa.montina_original

open Lean in
set_option maxHeartbeats 6000000 in
run_cmd do
  let env ← getEnv
  let mut localNames : NameSet := {}
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`XyeorexaFormalization).isPrefixOf name then
      for c in data.constNames do localNames := localNames.insert c
  let mut seen : NameSet := {}
  let mut pending : List Name := [``Xyeorexa.projective_and_montina]
  while !pending.isEmpty do
    let c := pending.head!
    pending := pending.tail!
    if seen.contains c then continue
    seen := seen.insert c
    let some info := env.find? c | throwError "Cannot inspect {c}"
    for d in info.getUsedConstantsAsSet do
      if localNames.contains d then pending := d :: pending
  for c in [``Xyeorexa.full_reduction, ``Xyeorexa.square_compact, ``Xyeorexa.nonvanishing,
            ``Xyeorexa.second_variation, ``Xyeorexa.HermitianAlgebra.contact_psd,
            ``Xyeorexa.HermitianAlgebra.firstMass_vanish, ``Xyeorexa.massFn_analytic,
            ``Xyeorexa.montina_of_theorem3, ``Xyeorexa.interior_rigidity] do
    unless seen.contains c do throwError "Missing expected dependency {c}"
  for c in [``Xyeorexa.theorem2, ``Xyeorexa.commonMass, ``Xyeorexa.FixedMass] do
    if seen.contains c then throwError "Unexpected dependence on {c}"
  logInfo m!"DOUBLE-CAP DEPENDENCY CHECK PASSED for {seen.toList.length} project declarations"
