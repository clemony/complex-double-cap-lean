import XyeorexaFormalization.Duality
import XyeorexaFormalization.CellRepresentation
import XyeorexaFormalization.CapQuadratic

/-! Theorem 2 of Xyeoréxa in the independent specification. -/
namespace Xyeorexa

theorem finite_sdp (n : ℕ) : FiniteSDP n :=
  finite_sdp_of_representation n hermitian_representation

theorem cap_test (d : ℕ) : CapTest d := by
  intro x z y L s hL hs h
  exact cap_quadratic x z y hL hs h

theorem theorem2 : Theorem2 :=
  volume_of_finite_sdp finite_sdp (fun n => cap_test (n+2))

theorem fixed_mass (n : ℕ) : FixedMass n := (theorem2 n).1

theorem finite_endpoint (n : ℕ) : FiniteEndpoint n := (theorem2 n).2

end Xyeorexa
