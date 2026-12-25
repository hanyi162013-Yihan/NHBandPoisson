module

public import NHBandPoisson.GinibreClippedLocalRemainder

/-! A clipped cubic changes by a quadratic-gradient term and a
cutoff-sized quadratic error under a displacement. -/

@[expose] public noncomputable section

namespace NHBandPoisson

variable {I : Type*} [Fintype I]
local notation "E" => EuclideanSpace ℝ I

theorem abs_sub_ginibreClippedFunction_le {F : E → ℝ} (hF : ContDiff ℝ 1 F)
    {T C : ℝ} (hT : 0<T) (hC : 0≤C)
    (hD : ∀ x, ‖fderiv ℝ F x‖≤C*‖ginibreEuclideanClip T x‖^2)
    (x u : E) :
    |F (x+u)-F x| ≤
      C*‖u‖*‖ginibreEuclideanClip T x‖^2 +
        2*C*(2*T*Real.sqrt (Fintype.card I:ℝ))*‖u‖^2 := by
  let G := ginibreEuclideanClip (I:=I) T
  let M := 2*T*Real.sqrt (Fintype.card I:ℝ)
  let S := Metric.closedBall x ‖u‖
  have hM : 0≤M := by unfold M; positivity
  have hX : x ∈ S := Metric.mem_closedBall_self (norm_nonneg _)
  have hU : x+u ∈ S := by unfold S; rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left]
  have hL (z : E) (hz : z ∈ S) :
      ‖fderiv ℝ F z‖≤C*(‖G x‖^2+2*M*‖u‖) := by
    have hz₀ : ‖z-x‖≤‖u‖ := by simpa only [S,Metric.mem_closedBall,dist_eq_norm] using hz
    have h := (lipschitzWith_ginibreEuclideanClip (I:=I) hT).dist_le_mul z x
    rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm] at h
    have hd : ‖G z‖-‖G x‖≤‖u‖ :=
      (norm_sub_norm_le _ _).trans (h.trans hz₀)
    have hCap (y : E) : ‖G y‖≤M := norm_ginibreEuclideanClip_le hT y
    have hSum : ‖G z‖+‖G x‖≤2*M := by linarith only [hCap z,hCap x]
    refine (hD z).trans (mul_le_mul_of_nonneg_left ?_ hC)
    have hMul : (‖G z‖-‖G x‖)*(‖G z‖+‖G x‖)≤‖u‖*(2*M) :=
      mul_le_mul hd hSum (by positivity) (norm_nonneg _)
    nlinarith only [hMul]
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hF.differentiable (by norm_num) z) hL (convex_closedBall _ _) hX hU
  rw [add_sub_cancel_left,Real.norm_eq_abs] at h
  exact h.trans_eq (by unfold M G; ring)

end NHBandPoisson
