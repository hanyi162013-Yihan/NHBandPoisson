module

public import NHBandPoisson.TailQuadraticExpansion

/-! Equal means and variances give equal linear and quadratic
contributions to a tail averaged over an independent shift. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Interval

namespace NHBandPoisson

set_option maxHeartbeats 1500000 in
theorem abs_integral_shifted_tail_sub_quadratic_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Measure ℝ} [IsProbabilityMeasure A] {g D : ℝ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hD : ∀ t, HasDerivAt g (D t) t)
    (hLip : ∀ s t, |D s-D t| ≤ K*|s-t|)
    (hTail : ∀ a b, A.real (Ioi a)-A.real (Ioi b) = ∫ t in a..b, g t)
    {Y : Ω → ℝ} (hY : Measurable Y) (hY₂ : MemLp Y 2 μ)
    {m V : ℝ} (hm : (∫ ω, Y ω ∂μ) = m) (hV : variance Y μ = V)
    (hI₃ : Integrable (fun ω ↦ |Y ω-m|^3) μ) (t : ℝ) :
    |(∫ ω, A.real (Ioi (t-Y ω)) ∂μ) -
      (A.real (Ioi (t-m)) - V*D (t-m)/2)| ≤ K*(∫ ω, |Y ω-m|^3 ∂μ) := by
  let a := t-m
  let F (ω : Ω) := A.real (Ioi (t-Y ω))
  let p := A.real (Ioi a)
  let J (ω : Ω) := (Y ω-m)*g a
  let E (ω : Ω) := (Y ω-m)^2*(D a/2)
  have hM : Measurable (fun y : ℝ ↦ A.real (Ioi (t-y))) :=
    (show Monotone (fun y : ℝ ↦ A.real (Ioi (t-y))) from fun y z hyz ↦
      measureReal_mono (Ioi_subset_Ioi (sub_le_sub_left hyz t))).measurable
  have hF : Integrable F μ := by
    refine Integrable.of_bound (hM.comp hY).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ F ω from ENNReal.toReal_nonneg)]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hp : Integrable (fun _ : Ω ↦ p) μ := integrable_const _
  have hI : Integrable (fun ω ↦ Y ω-m) μ :=
    (hY₂.integrable (by simp)).sub (integrable_const _)
  have hS : Integrable (fun ω ↦ (Y ω-m)^2) μ :=
    (hY₂.sub (memLp_const _)).integrable_sq
  have hJ : Integrable J μ := hI.mul_const _
  have hE : Integrable E μ := hS.mul_const _
  have hJ₀ : (∫ ω, J ω ∂μ) = 0 := by
    unfold J
    rw [integral_mul_const, integral_sub (hY₂.integrable (by simp)) (integrable_const m), hm]
    simp
  have hE₀ : (∫ ω, E ω ∂μ) = V*(D a/2) := by
    unfold E
    rw [integral_mul_const, ← hm, ← variance_eq_integral hY.aemeasurable, hV]
  have hEq :
      (∫ ω, F ω ∂μ) - (p - V*D a/2) = ∫ ω, F ω - p - J ω + E ω ∂μ := by
    have h₁ := integral_add ((hF.sub hp).sub hJ) hE
    have h₂ := integral_sub (hF.sub hp) hJ
    simp only [Pi.add_apply, Pi.sub_apply] at h₁ h₂
    rw [h₁,h₂,integral_sub hF hp,integral_const,probReal_univ,one_smul,hJ₀,hE₀]
    ring
  change |(∫ ω, F ω ∂μ) - (p-V*D a/2)| ≤ _
  rw [hEq, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (((hF.sub hp).sub hJ).add hE).abs (hI₃.const_mul K) fun ω ↦ ?_)
  have hh := abs_tail_difference_sub_quadratic_le hK hD hLip hTail (t-Y ω) a
  change |F ω-p-J ω+E ω| ≤ _
  have he : a-(t-Y ω) = Y ω-m := by unfold a; ring
  rw [he] at hh
  unfold J E
  exact (show |F ω-p-(Y ω-m)*g a+(Y ω-m)^2*(D a/2)| =
    |F ω-p-(Y ω-m)*g a+(Y ω-m)^2*D a/2| by congr 1; ring).le.trans hh

end NHBandPoisson
