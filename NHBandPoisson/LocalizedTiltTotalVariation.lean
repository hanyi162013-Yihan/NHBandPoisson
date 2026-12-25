module

public import NHBandPoisson.LocalizedProbabilityTotalVariation
public import Mathlib.MeasureTheory.Measure.Tilted

/-! A localized bound on an exponential tilt controls total variation
through the two exterior probabilities. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace NHBandPoisson

theorem tvDist_tilted_le_of_abs_le_on {X : Type*} [MeasurableSpace X]
    (Q : Measure X) [IsProbabilityMeasure Q] {U : X → ℝ}
    (hI : Integrable (fun x ↦ Real.exp (U x)) Q) {A : Set X}
    (hA : MeasurableSet A) (hPos : 0 < Q.real A) {d : ℝ} (hd : 0 ≤ d)
    (hU : ∀ x ∈ A, |U x| ≤ d) :
    tvDist (Q.tilted U) Q ≤
      2*(Real.exp (2*d)/Q.real A-1)+2*((Q.tilted U).real Aᶜ+Q.real Aᶜ) := by
  let Z := ∫ x, Real.exp (U x) ∂Q
  let c := Real.exp (2*d)/Q.real A
  let _ : NeZero Q := ⟨IsProbabilityMeasure.ne_zero Q⟩
  let _ : IsProbabilityMeasure (Q.tilted U) := isProbabilityMeasure_tilted hI
  have hZ₀ : 0 < Real.exp (-d)*Q.real A := mul_pos (Real.exp_pos _) hPos
  have hZ : Real.exp (-d)*Q.real A ≤ Z := by
    calc
      _ = ∫ x in A, Real.exp (-d) ∂Q := by
        simp only [integral_const,smul_eq_mul,measureReal_def,Measure.restrict_apply_univ,mul_comm]
      _ ≤ ∫ x in A, Real.exp (U x) ∂Q :=
        setIntegral_mono_on (integrable_const _) hI.integrableOn hA
          (fun x hx ↦ Real.exp_le_exp.mpr ((abs_le.mp (hU x hx)).1))
      _ ≤ _ := setIntegral_le_integral hI (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  have hQ : Q.real A ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hc : 1 ≤ c := by
    apply (le_div_iff₀ hPos).mpr
    rw [one_mul]
    exact hQ.trans (Real.one_le_exp (by positivity))
  refine tvDist_le_of_restrict_le_smul (Q.tilted U) Q hA hc ?_
  rw [Measure.tilted,restrict_withDensity hA,← withDensity_const]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem hA] with x hx
  apply ENNReal.ofReal_le_ofReal
  change Real.exp (U x)/Z ≤ c
  calc
    _ ≤ Real.exp d/Z := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ((abs_le.mp (hU x hx)).2))
      (hZ₀.trans_le hZ).le
    _ ≤ Real.exp d/(Real.exp (-d)*Q.real A) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le hZ₀ hZ
    _ = c := by
      unfold c
      rw [Real.exp_neg,div_mul_eq_div_div,div_inv_eq_mul,← Real.exp_add]
      rw [show d+d = 2*d by ring]

end NHBandPoisson
