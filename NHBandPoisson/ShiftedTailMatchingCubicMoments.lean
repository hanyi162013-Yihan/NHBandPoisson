module

public import NHBandPoisson.TailCubicExpansion

/-! Averaging a tail over centered shifts cancels all cubic terms when the
second and third moments agree. Only the two fourth moments enter the bound. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Interval

namespace NHBandPoisson

theorem integrable_pow_le_four
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : Measurable Y) (hI : Integrable (fun ω ↦ (Y ω)^4) μ)
    {k : ℕ} (hk : k ≤ 4) : Integrable (fun ω ↦ (Y ω)^k) μ := by
  refine ((integrable_const (1:ℝ)).add hI).mono' (hY.pow_const _).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [norm_pow,Real.norm_eq_abs]
  change |Y ω|^k ≤ 1+(Y ω)^4
  rcases le_or_gt |Y ω| 1 with h | h
  · exact ((pow_le_pow_left₀ (abs_nonneg _) h k).trans_eq (one_pow _)).trans
      (le_add_of_nonneg_right (by positivity))
  · have hp := pow_le_pow_right₀ h.le hk
    rw [show |Y ω|^4 = (Y ω)^4 by
      calc |Y ω|^4 = (|Y ω|^2)^2 := by ring
           _ = (Y ω)^4 := by rw [sq_abs]; ring] at hp
    exact hp.trans (le_add_of_nonneg_left zero_le_one)

set_option maxHeartbeats 1500000 in
theorem abs_integral_shifted_tail_sub_cubic_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Measure ℝ} [IsProbabilityMeasure A] {g D H : ℝ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hD : ∀ t, HasDerivAt g (D t) t) (hH : ∀ t, HasDerivAt D (H t) t)
    (hLip : ∀ s t, |H s-H t| ≤ K*|s-t|)
    (hTail : ∀ a b, A.real (Ioi a)-A.real (Ioi b) = ∫ t in a..b, g t)
    {Y : Ω → ℝ} (hY : Measurable Y) (hI₄ : Integrable (fun ω ↦ (Y ω)^4) μ)
    {V C : ℝ} (hMean : (∫ ω, Y ω ∂μ) = 0)
    (hVar : (∫ ω, (Y ω)^2 ∂μ) = V)
    (hCub : (∫ ω, (Y ω)^3 ∂μ) = C) (t : ℝ) :
    |(∫ ω, A.real (Ioi (t-Y ω)) ∂μ) -
      (A.real (Ioi t) - V*D t/2 + C*H t/6)| ≤ K*(∫ ω, (Y ω)^4 ∂μ) := by
  let F (ω : Ω) := A.real (Ioi (t-Y ω))
  let p := A.real (Ioi t)
  let J (ω : Ω) := (Y ω)*g t
  let E (ω : Ω) := (Y ω)^2*(D t/2)
  let R (ω : Ω) := (Y ω)^3*(H t/6)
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
  have hJ₀ : (∫ ω, J ω ∂μ) = 0 := by unfold J; rw [integral_mul_const,hMean,zero_mul]
  have hE₀ : (∫ ω, E ω ∂μ) = V*(D t/2) := by unfold E; rw [integral_mul_const,hVar]
  have hR₀ : (∫ ω, R ω ∂μ) = C*(H t/6) := by unfold R; rw [integral_mul_const,hCub]
  have hEq : (∫ ω, F ω ∂μ) - (p-V*D t/2+C*H t/6) =
      ∫ ω, F ω - p - J ω + E ω - R ω ∂μ := by
    have h₁ := integral_sub (hF.sub hp) hJ
    have h₂ := integral_add ((hF.sub hp).sub hJ) hE
    have h₃ := integral_sub (((hF.sub hp).sub hJ).add hE) hR
    simp only [Pi.add_apply,Pi.sub_apply] at h₁ h₂ h₃
    rw [h₃,h₂,h₁,integral_sub hF hp,integral_const,probReal_univ,one_smul,hJ₀,hE₀,hR₀]
    ring
  change |(∫ ω, F ω ∂μ) - (p-V*D t/2+C*H t/6)| ≤ _
  rw [hEq, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono ((((hF.sub hp).sub hJ).add hE).sub hR).abs (hI₄.const_mul K) fun ω ↦ ?_)
  have h := abs_tail_difference_sub_cubic_le hK hD hH hLip hTail (t-Y ω) t
  rw [show t-(t-Y ω) = Y ω by ring, show |Y ω|^4 = (Y ω)^4 by
    calc |Y ω|^4 = (|Y ω|^2)^2 := by ring
         _ = (Y ω)^4 := by rw [sq_abs]; ring] at h
  change |F ω-p-J ω+E ω-R ω| ≤ _
  refine (show |F ω-p-J ω+E ω-R ω| =
    |F ω-p-(Y ω)*g t+(Y ω)^2*D t/2-(Y ω)^3*H t/6| by congr 1; unfold J E R; ring).le.trans h

end NHBandPoisson
