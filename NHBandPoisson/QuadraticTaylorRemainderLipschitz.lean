module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! On a ball of radius (R), a bounded third derivative gives a Lipschitz
bound of order (R^2) for the second-order Taylor remainder. -/

@[expose] public noncomputable section

open Set
open scoped Matrix

namespace NHBandPoisson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def quadraticTaylorRemainder (f : E → ℝ) (x : E) : ℝ :=
  f x - f 0 - (fderiv ℝ f 0) x - (fderiv ℝ (fderiv ℝ f) 0) x x / 2

theorem contDiff_quadraticTaylorRemainder {f : E → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (quadraticTaylorRemainder f) := by
  unfold quadraticTaylorRemainder
  exact (((hf.sub contDiff_const).sub (fderiv ℝ f 0).contDiff).sub
    ((((fderiv ℝ (fderiv ℝ f) 0).contDiff.clm_apply contDiff_id).div_const (2 : ℝ))))

theorem hasFDerivAt_quadraticTaylorRemainder {f : E → ℝ} (hf : ContDiff ℝ 2 f) (z : E) :
    HasFDerivAt (quadraticTaylorRemainder f)
      (fderiv ℝ f z - fderiv ℝ f 0 - (fderiv ℝ (fderiv ℝ f) 0) z) z := by
  let D := fderiv ℝ f
  let H := fderiv ℝ D
  have hSym (u v : E) : H 0 u v = H 0 v u :=
    hf.contDiffAt.isSymmSndFDerivAt (by norm_num) u v
  have hQ := ((H 0).hasFDerivAt.clm_apply (hasFDerivAt_id z)).const_smul (1 / 2 : ℝ)
  have he : (1 / 2 : ℝ) •
      (H 0 z ∘L ContinuousLinearMap.id ℝ E + (H 0).flip z) = H 0 z := by
    ext u
    simp only [smul_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
    rw [hSym u z]
    ring
  simp only [id_eq, he] at hQ
  have h := (((hf.differentiable (by norm_num) z).hasFDerivAt.sub_const (f 0)).sub
    (D 0).hasFDerivAt).sub hQ
  convert h using 1
  ext u
  unfold quadraticTaylorRemainder D H
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem norm_fderiv_quadraticTaylorRemainder_le {f : E → ℝ} (hf : ContDiff ℝ 3 f)
    {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hBound : ∀ x : E, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ 3 f x‖ ≤ C)
    {x : E} (hx : ‖x‖ ≤ R) : ‖fderiv ℝ (quadraticTaylorRemainder f) x‖ ≤ C * R ^ 2 := by
  let D := fderiv ℝ f
  let H := fderiv ℝ D
  let S := Metric.closedBall (0 : E) R
  have hD : ContDiff ℝ 2 D := hf.fderiv_right (by norm_num)
  let A := iteratedFDeriv ℝ 2 f
  have hA : ContDiff ℝ 1 A := hf.iteratedFDeriv_right (by norm_num)
  have hZero : (0 : E) ∈ S := Metric.mem_closedBall_self hR
  have hS {z : E} : z ∈ S ↔ ‖z‖ ≤ R := by simp [S, dist_zero_right]
  have hABound (z : E) (hz : z ∈ S) : ‖fderiv ℝ A z‖ ≤ C := by
    unfold A
    rw [norm_fderiv_iteratedFDeriv]
    exact hBound z (hS.mp hz)
  have hHdiff (z : E) (hz : z ∈ S) : ‖H z - H 0‖ ≤ C * R := by
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hA.differentiable (by norm_num) z)
      hABound (convex_closedBall _ _) hZero hz
    rw [sub_zero] at h
    have hA' : ‖A z - A 0‖ ≤ C * R := h.trans (mul_le_mul_of_nonneg_left (hS.mp hz) hC)
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC hR)
    intro u
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg hC hR) (norm_nonneg u))
    intro v
    have he (x : E) : A x ![u, v] = H x u v := by
      unfold A H D
      rw [iteratedFDeriv_two_apply]
      rfl
    change ‖H z u v - H 0 u v‖ ≤ _
    rw [← he, ← he]
    calc
      _ = ‖(A z - A 0) ![u, v]‖ := rfl
      _ ≤ ‖A z - A 0‖ * (‖u‖ * ‖v‖) := by
        simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
          (A z - A 0).le_opNorm ![u, v]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hA' (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)
  have hDbound (z : E) (hz : z ∈ S) : ‖D z - D 0 - H 0 z‖ ≤ C * R ^ 2 := by
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le' (fun z _ ↦ hD.differentiable (by norm_num) z)
      hHdiff (convex_closedBall _ _) hZero hz
    rw [sub_zero] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (hS.mp hz) (mul_nonneg hC hR)).trans_eq (by ring))
  rw [(hasFDerivAt_quadraticTaylorRemainder (hf.of_le (by norm_num)) x).fderiv]
  exact hDbound x (hS.mpr hx)

theorem norm_sub_quadraticTaylorRemainder_le {f : E → ℝ} (hf : ContDiff ℝ 3 f)
    {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hBound : ∀ x : E, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ 3 f x‖ ≤ C)
    {x y : E} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖quadraticTaylorRemainder f x - quadraticTaylorRemainder f y‖ ≤ C * R ^ 2 * ‖x - y‖ := by
  apply Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hasFDerivAt_quadraticTaylorRemainder (hf.of_le (by norm_num)) z).differentiableAt)
    (fun z hz ↦ norm_fderiv_quadraticTaylorRemainder_le hf hR hC hBound
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz))
    (convex_closedBall (0 : E) R)
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hy)
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)

theorem quadraticTaylorRemainder_eq_line {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    let g (t : ℝ) := f (t • x)
    quadraticTaylorRemainder f x = g 1 - g 0 - deriv g 0 - iteratedDeriv 2 g 0 / 2 := by
  intro g
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  have hL (t : ℝ) : L t = t • x := by simp [L]
  have hOne : deriv g 0 = (fderiv ℝ f 0) x := by
    have h := ((hf.differentiable (by norm_num) (L 0)).hasFDerivAt.comp 0 L.hasFDerivAt).hasDerivAt
    change HasDerivAt g ((fderiv ℝ f (L 0)) (L 1)) 0 at h
    simpa only [map_zero, hL, one_smul, zero_smul] using h.deriv
  have hTwo : iteratedDeriv 2 g 0 = (fderiv ℝ (fderiv ℝ f) 0) x x := by
    change iteratedDeriv 2 (f ∘ L) 0 = _
    rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hf 0 (by norm_num)]
    change iteratedFDeriv ℝ 2 f (L 0) (fun _ ↦ L 1) = _
    rw [iteratedFDeriv_two_apply]
    simp only [hL, one_smul, zero_smul]
  rw [hOne, hTwo]
  simp only [g, one_smul, zero_smul, quadraticTaylorRemainder]

end NHBandPoisson
