module

public import NHBandPoisson.CrossoverStateFeedbackPerturbation

/-! Varying finite meshes have the same determinant limit when their
Hilbert–Schmidt perturbations and ordinary trace corrections vanish. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped Topology

namespace NHBandPoisson

theorem tendsto_sub_det_crossoverMesh_with_trace_correction
    {I : ℕ→Type*} [∀ n,Fintype (I n)] [∀ n,DecidableEq (I n)]
    (A B : ∀ n,Matrix (I n) (I n) ℂ) {H C : ℝ}
    (hA : ∀ᶠ n in atTop,ginibreComplexFrobeniusSq (A n)≤H)
    (hB : ∀ᶠ n in atTop,ginibreComplexFrobeniusSq (B n)≤H)
    (hTr : ∀ᶠ n in atTop,(A n).trace.re≤C)
    (hHS : Tendsto (fun n ↦ ginibreComplexFrobeniusSq (A n-B n)) atTop (𝓝 0)) :
    let f n := Complex.exp (A n-B n).trace*(1+B n).det
    Tendsto (fun n ↦ (1+A n).det-f n) atTop (𝓝 0) := by
  intro f
  let g (n : ℕ) := Real.exp (C+4*H+1)*Real.sqrt (ginibreComplexFrobeniusSq (A n-B n))
  have hg : Tendsto g atTop (𝓝 0) := by
    simpa only [g,Function.comp_apply,Real.sqrt_zero,mul_zero] using
      ((Real.continuous_sqrt.continuousAt.tendsto.comp hHS).const_mul (Real.exp (C+4*H+1)))
  have hErr : ∀ᶠ n in atTop,‖(1+A n).det-f n‖≤g n := by
    filter_upwards [hA,hB,hTr] with n hA hB hTr
    have h := norm_det_one_add_sub_exp_trace_mul_le (B n) (A n-B n)
    rw [show 1+B n+(A n-B n)=1+A n by abel,show B n+(A n-B n)=A n by abel] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hA,hB,hTr]))
      (Real.sqrt_nonneg _))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hErr hg

theorem tendsto_det_crossoverMesh_of_HS_trace
    {I : ℕ→Type*} [∀ n,Fintype (I n)] [∀ n,DecidableEq (I n)]
    (A B : ∀ n,Matrix (I n) (I n) ℂ) {H C : ℝ}
    (hA : ∀ᶠ n in atTop,ginibreComplexFrobeniusSq (A n)≤H)
    (hB : ∀ᶠ n in atTop,ginibreComplexFrobeniusSq (B n)≤H)
    (hTr : ∀ᶠ n in atTop,(A n).trace.re≤C)
    (hHS : Tendsto (fun n ↦ ginibreComplexFrobeniusSq (A n-B n)) atTop (𝓝 0))
    (hTrace : Tendsto (fun n ↦ (A n-B n).trace) atTop (𝓝 0))
    {z : ℂ} (hLim : Tendsto (fun n ↦ (1+B n).det) atTop (𝓝 z)) :
    Tendsto (fun n ↦ (1+A n).det) atTop (𝓝 z) := by
  let f (n : ℕ) := Complex.exp (A n-B n).trace*(1+B n).det
  have hf : Tendsto f atTop (𝓝 z) := by
    have h := ((Complex.continuous_exp.continuousAt.tendsto.comp hTrace).mul hLim)
    simpa only [f,Function.comp_apply,Complex.exp_zero,one_mul] using h
  have hZero := tendsto_sub_det_crossoverMesh_with_trace_correction A B hA hB hTr hHS
  have h := hZero.add hf
  simpa only [f,sub_add_cancel,zero_add] using h

theorem tendsto_sub_det_crossoverMesh_of_HS_trace
    {I : ℕ→Type*} [∀ n,Fintype (I n)] [∀ n,DecidableEq (I n)]
    (A B : ∀ n,Matrix (I n) (I n) ℂ) {H C : ℝ}
    (hA : ∀ᶠ n in atTop,ginibreComplexFrobeniusSq (A n)≤H)
    (hB : ∀ᶠ n in atTop,ginibreComplexFrobeniusSq (B n)≤H)
    (hTrA : ∀ᶠ n in atTop,(A n).trace.re≤C)
    (hTrB : ∀ᶠ n in atTop,(B n).trace.re≤C)
    (hHS : Tendsto (fun n ↦ ginibreComplexFrobeniusSq (A n-B n)) atTop (𝓝 0))
    (hTrace : Tendsto (fun n ↦ (A n-B n).trace) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (1+A n).det-(1+B n).det) atTop (𝓝 0) := by
  have hCorrected := tendsto_sub_det_crossoverMesh_with_trace_correction A B hA hB hTrA hHS
  have hExp : Tendsto (fun n ↦ Complex.exp (A n-B n).trace-1) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Complex.exp_zero,sub_self] using
      (Complex.continuous_exp.continuousAt.tendsto.comp hTrace).sub_const 1
  have hScale : Tendsto (fun n ↦ Real.exp (C+H/2)*‖Complex.exp (A n-B n).trace-1‖) atTop (𝓝 0) := by
    simpa only [norm_zero,mul_zero] using hExp.norm.const_mul (Real.exp (C+H/2))
  have hSmall : Tendsto (fun n ↦ (Complex.exp (A n-B n).trace-1)*(1+B n).det) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hScale
    filter_upwards [hB,hTrB] with n hBn hTrBn
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right ((norm_det_one_add_le_exp_ginibreTraceFrobenius (B n)).trans
      (Real.exp_le_exp.mpr (by linarith only [hBn,hTrBn]))) (norm_nonneg _)
  have h := hCorrected.add hSmall
  rw [add_zero] at h
  refine h.congr ?_
  intro n
  ring

end NHBandPoisson
