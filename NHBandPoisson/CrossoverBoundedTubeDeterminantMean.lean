module

public import NHBandPoisson.CrossoverCenterPhysicalDeterminantEnergy
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! A determinant convergence-in-probability estimate gives mean norm
convergence on any measurable tube with bounded determinant and mass. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 5400000 in
theorem tendsto_lintegral_crossoverBoundedTubeNormError_zero
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (μ : ∀ n,Measure (Ω n)) (D : ∀ n,Ω n→ℂ) (hD : ∀ n,Measurable (D n))
    (E : ∀ n,Set (Ω n)) (hE : ∀ n,MeasurableSet (E n)) (c : ℂ) {B C : ℝ}
    (hB : 0≤B) (hC : 0≤C)
    (hMass : ∀ᶠ n in atTop,μ n univ≤ENNReal.ofReal B)
    (hBound : ∀ᶠ n in atTop,∀ x∈E n,‖D n x‖≤C)
    (hProb : ∀ e>0,Tendsto (fun n ↦ μ n {x | e<‖D n x-c‖}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫⁻ x in E n,ENNReal.ofReal ‖D n x-c‖ ∂μ n) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  obtain ⟨a,ha,haε⟩ := exists_between hε
  have haTop : a≠⊤ := ne_of_lt (haε.trans_le le_top)
  let δ := a.toReal/(B+1)
  have hδ : 0<δ := div_pos (ENNReal.toReal_pos ha.ne' haTop) (by linarith)
  let S n : Set (Ω n) := {x | δ<‖D n x-c‖}
  have hS n : MeasurableSet (S n) := measurableSet_lt measurable_const ((hD n).sub_const c).norm
  let K := ENNReal.ofReal (C+‖c‖)
  have hSmall : ENNReal.ofReal δ*ENNReal.ofReal B≤a := by
    rw [← ENNReal.ofReal_mul hδ.le,← ENNReal.ofReal_toReal haTop]
    apply ENNReal.ofReal_le_ofReal
    calc
      δ*B≤δ*(B+1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _=a.toReal := div_mul_cancel₀ _ (by positivity)
  have hTail : Tendsto (fun n ↦ a+K*μ n (S n)) atTop (𝓝 a) := by
    have hk := (ENNReal.continuous_const_mul (a:=K) ENNReal.ofReal_ne_top).continuousAt.tendsto.comp (hProb δ hδ)
    have ha₀ : Tendsto (fun _ : ℕ ↦ a) atTop (𝓝 a) := tendsto_const_nhds
    simpa only [Function.comp_apply,mul_zero,add_zero] using ha₀.add hk
  filter_upwards [hMass,hBound,hTail.eventually_lt_const haε] with n hm hn hz
  refine le_of_lt (?_ : (∫⁻ x in E n,ENNReal.ofReal ‖D n x-c‖ ∂μ n)<ε)
  refine lt_of_le_of_lt ?_ hz
  rw [← lintegral_indicator (hE n)]
  calc
    _ ≤ ∫⁻ x,ENNReal.ofReal δ+(S n).indicator (fun _ ↦ K) x ∂μ n := by
      apply lintegral_mono
      intro x
      by_cases hx : x∈E n
      · rw [indicator_of_mem hx]
        change ENNReal.ofReal ‖D n x-c‖≤ENNReal.ofReal δ+(S n).indicator (fun _ ↦ K) x
        by_cases hy : x∈S n
        · rw [indicator_of_mem hy]
          have h : ‖D n x-c‖≤C+‖c‖ := (norm_sub_le (D n x) c).trans (add_le_add (hn x hx) le_rfl)
          exact (ENNReal.ofReal_le_ofReal h).trans (le_add_of_nonneg_left zero_le)
        · rw [indicator_of_notMem hy,add_zero]
          exact ENNReal.ofReal_le_ofReal (le_of_not_gt (show ¬δ<‖D n x-c‖ from hy))
      · rw [indicator_of_notMem hx]
        exact zero_le
    _ = ENNReal.ofReal δ*μ n univ+K*μ n (S n) := by
      rw [lintegral_add_left measurable_const,lintegral_const,lintegral_indicator (hS n),lintegral_const,
        Measure.restrict_apply_univ]
    _ ≤ _ := add_le_add ((mul_le_mul' le_rfl hm).trans hSmall) le_rfl

end NHBandPoisson
