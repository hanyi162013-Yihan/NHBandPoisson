module

public import NHBandPoisson.GinibreRetainedAngularCutoffFactor
public import NHBandPoisson.GinibreOutsideChartConditional

/-! Replacing the sharp angular exclusion by the smooth retained
cutoff costs only the original absolute mass away from a fixed
small-increment neighborhood. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "U[" k "," l "]" => (Fin (l+1)→G[k])

theorem ginibreRingAngularIncrement_closedHeightReadout {k l : ℕ}
    (u : G[k]) (y : U[k,l]) (hy : ginibreOrderedFinProduct y=1) (i : Fin (l+1)) :
    ginibreRingAngularIncrement (ginibreClosedHeightReadout u y) i=y i := by
  unfold ginibreRingAngularIncrement
  rw [ginibreClosedHeightReadout_rotate u y hy i,inv_mul_cancel_left]

set_option maxHeartbeats 4600000 in
theorem enorm_integral_ginibreRetainedAngularCutoff_sub_sharp_le
    {k l : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x : Ω→G[k]×U[k,l]) (hx : Measurable x)
    (hClose : ∀ᵐ u ∂μ,ginibreOrderedFinProduct (x u).2=1)
    (c : G[k]×U[k,l]→ℝ) (hc : Measurable c) (hcI : ∀ y,c y∈Icc (0:ℝ) 1)
    {ε θ : ℝ}
    (hOne : ∀ (a : G[k]) (y : U[k,l]),ginibreOrderedFinProduct y=1 →
      (∀ i,ginibreAngularStepEnergy (y i)<ε) → c (a,y)=1)
    (f : Ω→ℂ) (hf : Integrable f μ) :
    let Y (u : Ω) := ginibreClosedHeightReadout (x u).1 (x u).2
    let A := Y ⁻¹' (ginibreAngularFieldFailure θ)ᶜ
    let B := Y ⁻¹' ginibreAngularFieldFailure (min ε θ)
    ‖(∫ u in A,f u ∂μ)-(∫ u,(c (x u):ℂ)*f u ∂μ)‖ₑ≤
      ∫⁻ u in B,‖f u‖ₑ ∂μ := by
  intro Y A B
  have hY : Measurable Y := (measurable_ginibreClosedHeightReadout l).comp hx
  have hA : MeasurableSet A := (measurableSet_ginibreAngularFieldFailure θ).compl.preimage hY
  have hB : MeasurableSet B := (measurableSet_ginibreAngularFieldFailure (min ε θ)).preimage hY
  let g (u : Ω) := (c (x u):ℂ)*f u
  have hg : Integrable g μ := hf.norm.mono'
    (((Complex.measurable_ofReal.comp (hc.comp hx)).aestronglyMeasurable).mul hf.aestronglyMeasurable)
    (ae_of_all _ fun u ↦ by
      unfold g
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hcI _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hcI _).2)
  rw [← integral_indicator hA,← integral_sub (hf.indicator hA) hg]
  apply (enorm_integral_le_lintegral_enorm _).trans
  rw [← lintegral_indicator hB]
  apply lintegral_mono_ae
  filter_upwards [hClose] with u hu
  have hSmall : u∉B → ∀ i,ginibreAngularStepEnergy ((x u).2 i)<min ε θ := by
    intro h i
    apply lt_of_not_ge
    intro hi
    apply h
    change ∃ i,min ε θ≤ginibreAngularStepEnergy (ginibreRingAngularIncrement (Y u) i)
    exact ⟨i,(ginibreRingAngularIncrement_closedHeightReadout (x u).1 (x u).2 hu i).symm ▸ hi⟩
  by_cases hB₀ : u∈B
  · rw [indicator_of_mem hB₀]
    by_cases hA₀ : u∈A
    · rw [indicator_of_mem hA₀]
      have hEq : f u-(c (x u):ℂ)*f u=((1:ℝ)-c (x u):ℝ) • f u := by
        rw [Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul]
      change ‖f u-(c (x u):ℂ)*f u‖ₑ≤_
      rw [hEq,← ofReal_norm,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr (hcI _).2)]
      rw [← ofReal_norm (f u)]
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hcI _).1)
    · rw [indicator_of_notMem hA₀]
      change ‖0-(c (x u):ℂ)*f u‖ₑ≤_
      rw [zero_sub,enorm_neg,← ofReal_norm,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hcI _).1]
      rw [← ofReal_norm (f u)]
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_of_le_one_left (norm_nonneg _) (hcI _).2
  · have h1 : c (x u)=1 :=
      hOne (x u).1 (x u).2 hu (fun i ↦ (hSmall hB₀ i).trans_le (min_le_left _ _))
    have ha : u∈A := by
      rintro ⟨i,hi⟩
      rw [ginibreRingAngularIncrement_closedHeightReadout (x u).1 (x u).2 hu i] at hi
      exact (not_le_of_gt ((hSmall hB₀ i).trans_le (min_le_right _ _))) hi
    rw [indicator_of_notMem hB₀,indicator_of_mem ha]
    change ‖f u-(c (x u):ℂ)*f u‖ₑ≤0
    rw [h1,Complex.ofReal_one,one_mul,sub_self,enorm_zero]

end NHBandPoisson
