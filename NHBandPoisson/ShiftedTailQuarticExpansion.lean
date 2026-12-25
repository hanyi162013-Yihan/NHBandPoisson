module

public import NHBandPoisson.TailQuarticExpansion
public import NHBandPoisson.ShiftedTailMatchingCubicMoments

/-! Taking expectations in the quartic tail expansion isolates the fourth
central moment when the first three moments match. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Interval

namespace NHBandPoisson

set_option maxHeartbeats 1500000 in
theorem abs_integral_shifted_tail_sub_quartic_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Measure ℝ} [IsProbabilityMeasure A] {g D H T : ℝ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hD : ∀ t, HasDerivAt g (D t) t) (hH : ∀ t, HasDerivAt D (H t) t)
    (hT : ∀ t, HasDerivAt H (T t) t) (hLip : ∀ s t, |T s-T t| ≤ K*|s-t|)
    (hTail : ∀ a b, A.real (Ioi a)-A.real (Ioi b) = ∫ t in a..b, g t)
    {Y : Ω → ℝ} (hY : Measurable Y) (hI₄ : Integrable (fun ω ↦ (Y ω)^4) μ)
    (hI₅ : Integrable (fun ω ↦ |Y ω|^5) μ)
    {V C W : ℝ} (hMean : (∫ ω, Y ω ∂μ) = 0)
    (hVar : (∫ ω, (Y ω)^2 ∂μ) = V)
    (hCub : (∫ ω, (Y ω)^3 ∂μ) = C) (hFour : (∫ ω, (Y ω)^4 ∂μ) = W) (t : ℝ) :
    |(∫ ω, A.real (Ioi (t-Y ω)) ∂μ) -
      (A.real (Ioi t) - V*D t/2 + C*H t/6-W*T t/24)| ≤ K*(∫ ω, |Y ω|^5 ∂μ) := by
  let F (ω : Ω) := A.real (Ioi (t-Y ω))
  let p := A.real (Ioi t)
  let J (ω : Ω) := (Y ω)*g t
  let E (ω : Ω) := (Y ω)^2*(D t/2)
  let R (ω : Ω) := (Y ω)^3*(H t/6)
  let L (ω : Ω) := (Y ω)^4*(T t/24)
  have hM : Measurable (fun y : ℝ ↦ A.real (Ioi (t-y))) :=
    (show Monotone (fun y : ℝ ↦ A.real (Ioi (t-y))) from fun y z hyz ↦
      measureReal_mono (Ioi_subset_Ioi (sub_le_sub_left hyz t))).measurable
  have hF : Integrable F μ := by
    refine Integrable.of_bound (hM.comp hY).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ F ω from ENNReal.toReal_nonneg)]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hp : Integrable (fun _ : Ω ↦ p) μ := integrable_const _
  have hY₁ : Integrable Y μ := by
    simpa only [pow_one] using integrable_pow_le_four hY hI₄ (k := 1) (by decide)
  have hJ : Integrable J μ := hY₁.mul_const _
  have hE : Integrable E μ := (integrable_pow_le_four hY hI₄ (k := 2) (by decide)).mul_const _
  have hR : Integrable R μ := (integrable_pow_le_four hY hI₄ (k := 3) (by decide)).mul_const _
  have hL : Integrable L μ := hI₄.mul_const _
  have hJ₀ : (∫ ω, J ω ∂μ) = 0 := by unfold J; rw [integral_mul_const,hMean,zero_mul]
  have hE₀ : (∫ ω, E ω ∂μ) = V*(D t/2) := by unfold E; rw [integral_mul_const,hVar]
  have hR₀ : (∫ ω, R ω ∂μ) = C*(H t/6) := by unfold R; rw [integral_mul_const,hCub]
  have hL₀ : (∫ ω, L ω ∂μ) = W*(T t/24) := by unfold L; rw [integral_mul_const,hFour]
  have hEq : (∫ ω, F ω ∂μ) - (p-V*D t/2+C*H t/6-W*T t/24) =
      ∫ ω, F ω - p - J ω + E ω - R ω + L ω ∂μ := by
    have h₁ := integral_sub (hF.sub hp) hJ
    have h₂ := integral_add ((hF.sub hp).sub hJ) hE
    have h₃ := integral_sub (((hF.sub hp).sub hJ).add hE) hR
    have h₄ := integral_add ((((hF.sub hp).sub hJ).add hE).sub hR) hL
    simp only [Pi.add_apply,Pi.sub_apply] at h₁ h₂ h₃ h₄
    rw [h₄,h₃,h₂,h₁,integral_sub hF hp,integral_const,probReal_univ,one_smul,hJ₀,hE₀,hR₀,hL₀]
    ring
  change |(∫ ω, F ω ∂μ) - (p-V*D t/2+C*H t/6-W*T t/24)| ≤ _
  rw [hEq, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (((((hF.sub hp).sub hJ).add hE).sub hR).add hL).abs (hI₅.const_mul K) fun ω ↦ ?_)
  have h := abs_tail_difference_sub_quartic_le hK hD hH hT hLip hTail (t-Y ω) t
  rw [show t-(t-Y ω) = Y ω by ring] at h
  change |F ω-p-J ω+E ω-R ω+L ω| ≤ _
  refine (show |F ω-p-J ω+E ω-R ω+L ω| =
    |F ω-p-(Y ω)*g t+(Y ω)^2*D t/2-(Y ω)^3*H t/6+(Y ω)^4*T t/24| by
      congr 1
      unfold J E R L
      ring).le.trans h

end NHBandPoisson
