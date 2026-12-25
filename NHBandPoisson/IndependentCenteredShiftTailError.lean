module

public import NHBandPoisson.IndependentDensityShift

/-! A globally Lipschitz density gives a quadratic tail remainder.
Replacing an independent increment by its mean cancels the linear term. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

namespace NHBandPoisson

theorem abs_intervalIntegral_sub_mul_le_of_lipschitz {g : ℝ → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hLip : ∀ a b, |g a-g b| ≤ L*|a-b|) (a b : ℝ) :
    |(∫ t in a..b, g t) - (b-a)*g b| ≤ L*(b-a)^2 := by
  have hC : Continuous g := by
    have h : LipschitzWith L.toNNReal g := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [Real.coe_toNNReal _ hL, Real.dist_eq, Real.dist_eq]
      exact hLip x y
    exact h.continuous
  have hI : IntervalIntegrable g volume a b := hC.intervalIntegrable _ _
  have hConst : IntervalIntegrable (fun _ : ℝ ↦ g b) volume a b := intervalIntegrable_const
  have he : (∫ _ : ℝ in a..b, g b) = (b-a)*g b := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [← he, ← intervalIntegral.integral_sub hI hConst]
  have hB : ‖∫ t in a..b, g t - g b‖ ≤ (L*|b-a|)*|b-a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    rw [Real.norm_eq_abs]
    refine (hLip t b).trans (mul_le_mul_of_nonneg_left ?_ hL)
    rcases le_total a b with hab | hba
    · rw [uIoc_of_le hab] at ht
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_nonneg (sub_nonneg.mpr hab)]
      linarith [ht.1]
    · rw [uIoc_of_ge hba] at ht
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le), abs_of_nonpos (sub_nonpos.mpr hba)]
      linarith [ht.2]
  rw [Real.norm_eq_abs] at hB
  exact hB.trans_eq (by rw [mul_assoc, ← pow_two, sq_abs])

theorem abs_measureReal_Ioi_sub_Ioi_sub_linear_le {A : Measure ℝ} {g : ℝ → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hLip : ∀ a b, |g a - g b| ≤ L*|a-b|)
    (hTail : ∀ a b, A.real (Ioi a) - A.real (Ioi b) = ∫ t in a..b, g t) (a b : ℝ) :
    |A.real (Ioi a) - A.real (Ioi b) - (b-a)*g b| ≤ L*(b-a)^2 := by
  rw [hTail]
  exact abs_intervalIntegral_sub_mul_le_of_lipschitz hL hLip a b

set_option maxHeartbeats 1500000 in
theorem abs_measureReal_exceedance_sub_mean_le_of_lipschitz_density
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} {g : ℝ → ℝ} {L : ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hInd : IndepFun X Y μ) (hY₂ : MemLp Y 2 μ)
    (hL : 0 ≤ L) (hLip : ∀ a b, |g a-g b| ≤ L*|a-b|)
    (hTail : ∀ a b, (μ.map X).real (Ioi a) - (μ.map X).real (Ioi b) = ∫ t in a..b, g t)
    (t : ℝ) :
    let m := ∫ ω, Y ω ∂μ
    |(μ.map (fun ω ↦ X ω+Y ω)).real (Ioi t) - (μ.map X).real (Ioi (t-m))| ≤
      L*variance Y μ := by
  intro m
  let A := μ.map X
  let F (ω : Ω) := A.real (Ioi (t-Y ω))
  let p := A.real (Ioi (t-m))
  let J (ω : Ω) := (Y ω-m)*g (t-m)
  have hA : IsProbabilityMeasure A :=
    ⟨by unfold A; rw [Measure.map_apply hX MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hM : Measurable (fun y : ℝ ↦ A.real (Ioi (t-y))) :=
    (show Monotone (fun y : ℝ ↦ A.real (Ioi (t-y))) from fun y z hyz ↦
      measureReal_mono (Ioi_subset_Ioi (sub_le_sub_left hyz t))).measurable
  have hF : Integrable F μ := by
    refine Integrable.of_bound (hM.comp hY).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ F ω from ENNReal.toReal_nonneg)]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hP : Integrable (fun _ : Ω ↦ p) μ := integrable_const _
  have hYI : Integrable Y μ := hY₂.integrable (by simp)
  have hJ : Integrable J μ := (hYI.sub (integrable_const _)).mul_const _
  have hMean : (∫ ω, Y ω-m ∂μ) = 0 := by
    rw [integral_sub hYI (integrable_const m)]
    simp [m]
  have hJ₀ : (∫ ω, J ω ∂μ) = 0 := by
    unfold J
    rw [integral_mul_const, hMean, zero_mul]
  have hEq : (μ.map (fun ω ↦ X ω+Y ω)).real (Ioi t) - p =
      ∫ ω, (F ω - p) - J ω ∂μ := by
    change _ = ∫ ω, (F - (fun _ : Ω ↦ p)) ω - J ω ∂μ
    rw [integral_sub (hF.sub hP) hJ, hJ₀, sub_zero]
    simp only [Pi.sub_apply]
    rw [integral_sub hF hP, integral_const, probReal_univ, one_smul, measureReal_map_add_Ioi_of_indepFun hX hY hInd]
  have hSq : Integrable (fun ω ↦ (Y ω-m)^2) μ :=
    (hY₂.sub (memLp_const m)).integrable_sq
  change |(μ.map (fun ω ↦ X ω+Y ω)).real (Ioi t)-p| ≤ _
  rw [hEq, variance_eq_integral hY.aemeasurable, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono ((hF.sub hP).sub hJ).abs (hSq.const_mul L) fun ω ↦ ?_)
  have h := abs_measureReal_Ioi_sub_Ioi_sub_linear_le hL hLip hTail (t-Y ω) (t-m)
  rw [show (t-m)-(t-Y ω) = Y ω-m by ring] at h
  exact h

end NHBandPoisson
