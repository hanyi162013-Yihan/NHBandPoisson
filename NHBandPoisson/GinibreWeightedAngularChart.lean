module

public import NHBandPoisson.GinibreAngularAbsoluteLikelihood
public import NHBandPoisson.GinibreAngularHeatCutoff
public import NHBandPoisson.GinibreClosedAngularHeight
public import NHBandPoisson.GinibreHeatChartOriginalMaximum

/-! The absolute cutoff weight is carried by the small-step chart, so
almost-sure angular closure transfers to the retained scalar measure. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {k l : ℕ}
local notation "G" => ComplexUnitary (Fin k)
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "J" => Fin (l+1)
local notation "Ω" => (J → G)

theorem measurableSet_ginibreAngularSmallStepChart (ε : ℝ) :
    MeasurableSet {x : Ω | ∀ i, ginibreAngularStepEnergy (x i)<ε} := by
  rw [show {x : Ω | ∀ i, ginibreAngularStepEnergy (x i)<ε}=
    ⋂ i : J, {x : Ω | ginibreAngularStepEnergy (x i)<ε} by ext x; simp]
  exact MeasurableSet.iInter fun i ↦ measurableSet_lt
    (measurable_ginibreAngularStepEnergy.comp (measurable_pi_apply i)) measurable_const

theorem ginibreAngularAbsoluteLikelihood_withDensity_eq_restrict
    (ν : Measure Ω) {ε : ℝ} (hε : 0<ε) (u : Ω → ℝ) :
    let S : Set Ω := {x | ∀ i, ginibreAngularStepEnergy (x i)<ε}
    let w := ginibreAngularAbsoluteLikelihood (ginibreAngularHeatCutoff ε) u
    ν.withDensity w=(ν.restrict S).withDensity w := by
  intro S w
  have hS : MeasurableSet S := measurableSet_ginibreAngularSmallStepChart ε
  have hNull : (ν.withDensity w) Sᶜ=0 := by
    rw [withDensity_apply _ hS.compl]
    have hEq : (∫⁻ x in Sᶜ, w x ∂ν)=(∫⁻ _ in Sᶜ, (0:ℝ≥0∞) ∂ν) := by
      apply setLIntegral_congr_fun hS.compl
      intro x hx
      change ¬ (∀ i, ginibreAngularStepEnergy (x i)<ε) at hx
      obtain ⟨i,hi⟩ := not_forall.mp hx
      unfold w ginibreAngularAbsoluteLikelihood
      rw [ginibreAngularHeatCutoff_eq_zero hε x i (le_of_not_gt hi),zero_mul,ENNReal.ofReal_zero]
    rw [hEq,lintegral_zero]
  have hGood : ∀ᵐ x ∂ν.withDensity w, x∈S := ae_iff.mpr hNull
  have h := Measure.restrict_eq_self_of_ae_mem hGood
  rw [restrict_withDensity hS] at h
  exact h.symm

theorem ae_ginibreAngularAbsoluteLikelihood_closed_height
    (ν : Measure Ω) {ε : ℝ} (hε : 0<ε) (u : Ω → ℝ)
    (ξ : Ω → J → M) (hHerm : ∀ x i, (ξ x i).IsHermitian)
    (hClosed : ∀ᵐ x ∂ν.restrict {x | ∀ i, ginibreAngularStepEnergy (x i)<ε},
      ginibreOrderedFinProduct (fun i ↦ ginibreHermitianExponential (ξ x i) (hHerm x i))=1) :
    ∀ᵐ x ∂ν.withDensity (ginibreAngularAbsoluteLikelihood (ginibreAngularHeatCutoff ε) u),
      ∀ a : G, ∀ i : J,
        let γ (j : J) := ginibreHermitianExponential (ξ x j) (hHerm x j)
        let Y := ginibreClosedHeightReadout a γ
        Y (finRotate (l+1) i)=Y i*γ i := by
  rw [ginibreAngularAbsoluteLikelihood_withDensity_eq_restrict ν hε u]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [hClosed] with x hx a i
  exact ginibreClosedHeightReadout_rotate a _ hx i

end NHBandPoisson
