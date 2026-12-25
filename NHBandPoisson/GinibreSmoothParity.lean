module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! A smooth local even function has quadratic displacement from its value at zero. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem fderiv_zero_of_eventually_even {f : E → F} (hf : DifferentiableAt ℝ f 0)
    (he : ∀ᶠ x in 𝓝 (0:E), f (-x)=f x) : fderiv ℝ f 0=0 := by
  have hn : HasFDerivAt (fun x : E ↦ -x) (-(1:E →L[ℝ] E)) 0 := (hasFDerivAt_id _).neg
  have hd : HasFDerivAt f (fderiv ℝ f 0) (-(0:E)) := by
    simpa only [neg_zero] using hf.hasFDerivAt
  have heEq : (f ∘ fun x : E ↦ -x) =ᶠ[𝓝 0] f := he
  have h := (hd.comp 0 hn).congr_of_eventuallyEq heEq.symm
  have hD := hf.hasFDerivAt.unique h
  apply ContinuousLinearMap.ext
  intro x
  have hx := congrArg (fun A : E →L[ℝ] F ↦ A x) hD
  change fderiv ℝ f 0 x=fderiv ℝ f 0 (-x) at hx
  rw [map_neg] at hx
  change fderiv ℝ f 0 x=0
  calc
    _ = (1/2:ℝ) • (fderiv ℝ f 0 x+fderiv ℝ f 0 x) := by module
    _ = 0 := by rw [← sub_neg_eq_add,← hx,sub_self,smul_zero]

theorem exists_norm_sub_le_sq_of_fderiv_zero {f : E → F} (hf : ContDiffAt ℝ 2 f 0)
    (h0 : fderiv ℝ f 0=0) :
    ∃ C r : ℝ, 0<C ∧ 0<r ∧ ∀ x : E, ‖x‖<r → ‖f x-f 0‖≤C*‖x‖^2 := by
  let g := fderiv ℝ f
  have hg : ContDiffAt ℝ 1 g 0 := hf.fderiv_right (by norm_num)
  obtain ⟨K,s,hs,hlip⟩ := hg.exists_lipschitzOnWith
  change g 0=0 at h0
  have hD : ∀ᶠ x in 𝓝 (0:E), DifferentiableAt ℝ f x :=
    (hf.eventually (by norm_num)).mono (fun _ h ↦ h.differentiableAt (by norm_num))
  obtain ⟨r,hr,hBall⟩ := Metric.eventually_nhds_iff_ball.mp (hD.and hs)
  refine ⟨(K:ℝ)+1,r,by positivity,hr,fun x hx ↦ ?_⟩
  let t := Metric.closedBall (0:E) ‖x‖
  have ht : t ⊆ Metric.ball 0 r := by
    intro y hy
    change y ∈ Metric.closedBall (0:E) ‖x‖ at hy
    rw [Metric.mem_closedBall,dist_zero_right] at hy
    exact Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hy.trans_lt hx)
  have hx₀ : x ∈ t := by simp [t,Metric.mem_closedBall,dist_zero_right]
  have h0₀ : (0:E) ∈ t := Metric.mem_closedBall_self (norm_nonneg _)
  have hBound (y : E) (hy : y ∈ t) : ‖g y‖≤(K:ℝ)*‖x‖ := by
    have h := hlip.norm_sub_le ((hBall _ (ht hy)).2) (mem_of_mem_nhds hs)
    simp only [h0,sub_zero] at h
    have hy' : ‖y‖≤‖x‖ := by simpa only [t,Metric.mem_closedBall,dist_zero_right] using hy
    exact h.trans (mul_le_mul_of_nonneg_left hy' K.coe_nonneg)
  have h := (convex_closedBall (0:E) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy ↦ (hBall _ (ht hy)).1) hBound h0₀ hx₀
  rw [sub_zero] at h
  exact h.trans (by rw [mul_assoc,← pow_two]; gcongr; linarith)

theorem exists_norm_sub_le_sq_of_eventually_even {f : E → F} (hf : ContDiffAt ℝ 2 f 0)
    (he : ∀ᶠ x in 𝓝 (0:E), f (-x)=f x) :
    ∃ C r : ℝ, 0<C ∧ 0<r ∧ ∀ x : E, ‖x‖<r → ‖f x-f 0‖≤C*‖x‖^2 :=
  exists_norm_sub_le_sq_of_fderiv_zero hf
    (fderiv_zero_of_eventually_even (hf.differentiableAt (by norm_num)) he)

theorem eventually_fderiv_even_of_eventually_odd {f : E → F} (hf : ContDiffAt ℝ 1 f 0)
    (ho : ∀ᶠ x in 𝓝 (0:E), f (-x)= -f x) :
    ∀ᶠ x in 𝓝 (0:E), fderiv ℝ f (-x)=fderiv ℝ f x := by
  have hD : ∀ᶠ x in 𝓝 (0:E), DifferentiableAt ℝ f x :=
    (hf.eventually (by norm_num)).mono (fun _ h ↦ h.differentiableAt (by norm_num))
  obtain ⟨r,hr,hBall⟩ := Metric.eventually_nhds_iff_ball.mp (hD.and ho)
  filter_upwards [Metric.ball_mem_nhds (0:E) hr] with x hx
  have hnx : -x ∈ Metric.ball 0 r := by
    simpa only [Metric.mem_ball,dist_zero_right,norm_neg] using hx
  have hNeg : HasFDerivAt (fun y : E ↦ -y) (-(1:E →L[ℝ] E)) x := (hasFDerivAt_id x).neg
  have hComp := (hBall _ hnx).1.hasFDerivAt.comp x hNeg
  have hEq : (fun y ↦ -f y) =ᶠ[𝓝 x] (f ∘ fun y ↦ -y) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    exact (hBall _ hy).2.symm
  have h := ((hBall _ hx).1.hasFDerivAt.neg).unique (hComp.congr_of_eventuallyEq hEq)
  apply ContinuousLinearMap.ext
  intro y
  have hy := congrArg (fun A : E →L[ℝ] F ↦ A y) h
  change -(fderiv ℝ f x y)=fderiv ℝ f (-x) (-y) at hy
  rw [map_neg] at hy
  exact (neg_injective hy).symm

theorem exists_norm_fderiv_sub_le_sq_of_eventually_odd {f : E → F} (hf : ContDiffAt ℝ 3 f 0)
    (ho : ∀ᶠ x in 𝓝 (0:E), f (-x)= -f x) :
    ∃ C r : ℝ, 0<C ∧ 0<r ∧ ∀ x : E, ‖x‖<r →
      ‖fderiv ℝ f x-fderiv ℝ f 0‖≤C*‖x‖^2 :=
  exists_norm_sub_le_sq_of_eventually_even (hf.fderiv_right (by norm_num))
    (eventually_fderiv_even_of_eventually_odd (hf.of_le (by norm_num)) ho)

end NHBandPoisson
