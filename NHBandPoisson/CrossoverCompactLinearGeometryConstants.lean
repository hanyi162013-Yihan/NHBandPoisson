module

public import NHBandPoisson.CrossoverCompactBridgeLinearRealLimit
public import NHBandPoisson.CrossoverCompactGaussianPairCommutator
public import NHBandPoisson.CrossoverCompactGaussianDetQuadraticMoment

/-! In the compact real-action limit the commutator and determinant
terms are explicit. Only the ordinary quartic trace score remains
in the Gaussian expectation in this expression. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

local notation "V[" k "]" => (Fin k×Fin k→ℝ)

set_option maxHeartbeats 7800000 in
theorem crossoverCompactLinearActionRealLimit_eq_quartic_and_geometry (k : ℕ) (T S q : ℝ) :
    let γ := Measure.pi (fun _ : Fin k×Fin k ↦ gaussianReal 0 1)
    let a := ginibreAngularIncrementWeight q
    let b := 1-a
    let d := -a/b
    let r := Real.sqrt ((b⁻¹)^2/(1-d^2))
    let α := ginibreAngularIncrementWeight 0
    let β := 1-α
    let f (x : V[k]×V[k]) := (r • x.2,b⁻¹ • x.1+(d*r) • x.2)
    crossoverCompactLinearActionRealLimit k T S q =
      (T*S)*(∫ x,crossoverCompactStandardizedQuartic q (f x) ∂γ.prod γ)-
        ((1-q)/36)*((a*b)^2*((T*S)*((r*b⁻¹)^2*(2*(k:ℝ)*((k:ℝ)^2-1)))))+
        ((k:ℝ)^3*T/3)*((β*b⁻¹)^2+(α*r+β*(d*r))^2) := by
  intro γ a b d r α β f
  have hComm : (∫ x,crossoverCompactStandardizedCommutator (f x) ∂γ.prod γ)=
      (r*b⁻¹)^2*(2*(k:ℝ)*((k:ℝ)^2-1)) :=
    integral_crossoverCompactStandardizedCommutator_adjacent k r b⁻¹ (d*r)
  have hDet : (∫ x,crossoverCompactStandardizedDetQuadratic (f x) ∂γ.prod γ)=
      (-(1/3:ℝ))*(k:ℝ)^2*((β*b⁻¹)^2+(α*r+β*(d*r))^2) :=
    integral_crossoverCompactStandardizedDetQuadratic_adjacent k r b⁻¹ (d*r)
  change (T*S)*(∫ x,crossoverCompactStandardizedQuartic q (f x) ∂γ.prod γ)-
    ((1-q)/36)*((a*b)^2*((T*S)*(∫ x,crossoverCompactStandardizedCommutator (f x) ∂γ.prod γ)))-
    (k:ℝ)*(T*(∫ x,crossoverCompactStandardizedDetQuadratic (f x) ∂γ.prod γ))=_
  rw [hComm,hDet]
  ring

end NHBandPoisson
