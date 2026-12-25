module

public import NHBandPoisson.PoissonSwitchVarianceRealLength

/-! Bounded independent scores, each positively correlated with a
square-integrable observable, give a lower bound on its variance. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace NHBandPoisson

theorem variance_ge_card_mul_sq_of_independent_scores {Ω I : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ)
    (s : Finset I) (Y : I → Ω → ℝ) (hMeas : ∀ i ∈ s, Measurable (Y i))
    (hBound : ∀ i ∈ s, ∀ᵐ w ∂μ, |Y i w| ≤ 1)
    (hInd : Set.Pairwise ↑s (fun i j ↦ IndepFun (Y i) (Y j) μ))
    {g : ℝ} (hg : 0 < g) (hCov : ∀ i ∈ s, g ≤ cov[X,Y i;μ]) :
    (s.card : ℝ)*g^2 ≤ Var[X;μ] := by
  have hY i (hi : i ∈ s) : MemLp (Y i) 2 μ := by
    refine (memLp_const (1:ℝ)).mono' (hMeas i hi).aestronglyMeasurable ?_
    filter_upwards [hBound i hi] with w hw
    simpa only [Real.norm_eq_abs] using hw
  have hEach i (hi : i ∈ s) : Var[Y i;μ] ≤ 1 := by
    rw [variance_eq_sub (hY i hi)]
    apply (sub_le_self _ (sq_nonneg _)).trans
    have hOne : (∫ _ : Ω, (1:ℝ) ∂μ) = 1 := by simp
    rw [← hOne]
    apply integral_mono_ae ((memLp_two_iff_integrable_sq (hY i hi).aestronglyMeasurable).mp (hY i hi))
      (integrable_const (1:ℝ))
    filter_upwards [hBound i hi] with w hw
    rw [← sq_abs (Y i w)]
    exact (pow_le_pow_left₀ (abs_nonneg _) hw 2).trans_eq (one_pow 2)
  let S := ∑ i ∈ s, Y i
  have hS : MemLp S 2 μ := memLp_finsetSum' s hY
  have hVS : Var[S;μ] ≤ (s.card : ℝ) := by
    rw [show S = ∑ i ∈ s, Y i from rfl, IndepFun.variance_sum hY hInd]
    calc
      _ ≤ ∑ _ ∈ s, (1:ℝ) := Finset.sum_le_sum hEach
      _ = _ := by simp
  have hCS : (s.card : ℝ)*g ≤ cov[X,S;μ] := by
    rw [show S = ∑ i ∈ s, Y i from rfl, covariance_sum_right' hY hX]
    calc
      _ = ∑ _ ∈ s, g := by simp
      _ ≤ _ := Finset.sum_le_sum hCov
  have h := abs_covariance_le_scaled_variance hX hS (inv_pos.mpr hg)
  have hUpper : 2*((s.card : ℝ)*g) ≤ g⁻¹*Var[X;μ]+(s.card:ℝ)*g := by
    calc
      _ ≤ 2*|cov[X,S;μ]| := by gcongr; exact hCS.trans (le_abs_self _)
      _ ≤ _ := h
      _ ≤ _ := by
        rw [div_inv_eq_mul]
        gcongr
  apply (mul_le_mul_iff_right₀ (inv_pos.mpr hg)).mp
  have he : g⁻¹*g^2 = g := by field_simp
  rw [mul_left_comm,he]
  nlinarith only [hUpper]

end NHBandPoisson
