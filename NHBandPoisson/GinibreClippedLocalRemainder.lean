module

public import NHBandPoisson.GinibreAnalyticCubicRemainder
public import NHBandPoisson.GinibreEuclideanClip

/-! A small smooth cutoff preserves the local odd cubic and its quadratic derivative bound. -/

@[expose] public noncomputable section

open Asymptotics Filter
open scoped Topology

namespace NHBandPoisson

variable {I : Type*} [Fintype I]
local notation "E" => EuclideanSpace ℝ I

theorem exists_ginibreClippedLocalRemainder {f : E → ℝ}
    (hf : ContDiffAt ℝ ⊤ f 0) (hCubic : f =O[𝓝 (0:E)] (fun x ↦ ‖x‖^3)) :
    ∃ C r : ℝ, 0<C ∧ 0<r ∧ ∃ P : E [×3]→L[ℝ] ℝ, ∀ {T : ℝ}, 0<T →
      2*T*Real.sqrt (Fintype.card I:ℝ)<r →
      let F := f ∘ ginibreEuclideanClip T
      ContDiff ℝ 1 F ∧
      (∀ x : E, |F x| ≤ C*(2*T*Real.sqrt (Fintype.card I:ℝ))^3) ∧
      (∀ x : E, |F x-P (fun _ ↦ ginibreEuclideanClip T x)|≤C*‖ginibreEuclideanClip T x‖^4) ∧
      (∀ x : E, ‖fderiv ℝ F x‖≤C*‖ginibreEuclideanClip T x‖^2) := by
  obtain ⟨P,hQuartic,hGrad⟩ := exists_ginibreCubicTaylor_and_gradient hf hCubic
  obtain ⟨C₃,hC₃,hF₃⟩ := hCubic.exists_pos
  obtain ⟨C₄,hC₄,hF₄⟩ := hQuartic.exists_pos
  obtain ⟨C₂,hC₂,hF₂⟩ := hGrad.exists_pos
  let C := max C₂ (max C₃ C₄)
  have hCm₁ : C₂≤C := le_max_left _ _
  have hCm₂ : C₃≤C := (le_max_left _ _).trans (le_max_right _ _)
  have hCm₃ : C₄≤C := (le_max_right _ _).trans (le_max_right _ _)
  have hSm : ∀ᶠ x : E in 𝓝 0, ContDiffAt ℝ 1 f x :=
    ((hf.of_le (show (2:WithTop ℕ∞)≤⊤ from le_top)).eventually (by norm_num)).mono
      fun x hx ↦ hx.of_le (by norm_num)
  have hEv₃ := isBigOWith_iff.mp hF₃
  have hEv₄ := isBigOWith_iff.mp hF₄
  have hEv₂ := isBigOWith_iff.mp hF₂
  obtain ⟨r,hr,hBall⟩ := Metric.eventually_nhds_iff_ball.mp
    (hSm.and (hEv₃.and (hEv₄.and hEv₂)))
  refine ⟨C,r,hC₂.trans_le hCm₁,hr,P,?_⟩
  intro T hT hR F
  let G := ginibreEuclideanClip (I:=I) T
  let a := 2*T*Real.sqrt (Fintype.card I:ℝ)
  have ha : 0≤a := by unfold a; positivity
  have hG : ContDiff ℝ 1 G := contDiff_ginibreEuclideanClip T
  have hGa (x : E) : ‖G x‖≤a := norm_ginibreEuclideanClip_le hT x
  have hGb (x : E) : G x ∈ Metric.ball (0:E) r := by
    rw [Metric.mem_ball,dist_zero_right]
    exact (hGa x).trans_lt hR
  have hDiff (x : E) : ContDiffAt ℝ 1 f (G x) := (hBall _ (hGb x)).1
  refine ⟨contDiff_iff_contDiffAt.mpr (fun x ↦ (hDiff x).comp x hG.contDiffAt),?_,?_,?_⟩
  · intro x
    have h := (hBall _ (hGb x)).2.1
    change ‖f (G x)‖≤C₃*‖‖G x‖^3‖ at h
    rw [Real.norm_eq_abs,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] at h
    exact h.trans (mul_le_mul hCm₂ (pow_le_pow_left₀ (norm_nonneg _) (hGa x) 3)
      (by positivity) (hC₃.trans_le hCm₂).le)
  · intro x
    have h := (hBall _ (hGb x)).2.2.1
    change ‖f (G x)-P (fun _ ↦ G x)‖≤C₄*‖‖G x‖^4‖ at h
    rw [Real.norm_eq_abs,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] at h
    exact h.trans (mul_le_mul_of_nonneg_right hCm₃ (by positivity))
  · intro x
    have hg := (hBall _ (hGb x)).2.2.2
    change ‖fderiv ℝ f (G x)‖≤C₂*‖‖G x‖^2‖ at hg
    rw [Real.norm_of_nonneg (sq_nonneg _)] at hg
    change ‖fderiv ℝ (f ∘ G) x‖≤C*‖G x‖^2
    rw [fderiv_comp x ((hDiff x).differentiableAt (by norm_num)) (hG.differentiable (by norm_num) x)]
    calc
      _ ≤ ‖fderiv ℝ f (G x)‖*‖fderiv ℝ G x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (C₂*‖G x‖^2)*1 := mul_le_mul hg (norm_fderiv_ginibreEuclideanClip_le hT x)
        (norm_nonneg _) (by positivity)
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hCm₁ (sq_nonneg _)

end NHBandPoisson
