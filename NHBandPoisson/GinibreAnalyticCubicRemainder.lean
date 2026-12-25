module

public import NHBandPoisson.GinibreSmoothParity
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Analytic functions of cubic size have an odd leading term and quadratic gradients. -/

@[expose] public noncomputable section

open Asymptotics Filter
open scoped Topology

namespace NHBandPoisson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private theorem isBigO_norm_pow_of_le {a b : ℕ} (h : a≤b) :
    (fun x : E ↦ ‖x‖^b) =O[𝓝 (0:E)] (fun x ↦ ‖x‖^a) := by
  apply IsBigO.of_bound 1
  filter_upwards [Metric.ball_mem_nhds (0:E) (by norm_num : (0:ℝ)<1)] with x hx
  have hx' : ‖x‖ < 1 := by simpa only [Metric.mem_ball,dist_zero_right] using hx
  have hNorm : ‖x‖≤1 := hx'.le
  simpa only [Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) _),one_mul] using
    pow_le_pow_of_le_one (norm_nonneg x) hNorm h

theorem apply_eq_zero_of_hasFPowerSeriesAt_isBigO_pow {f : E → ℝ}
    {p : FormalMultilinearSeries ℝ E ℝ} (hf : HasFPowerSeriesAt f p 0) {m : ℕ}
    (hF : f =O[𝓝 (0:E)] (fun x ↦ ‖x‖^m)) :
    ∀ n, n<m → ∀ x, p n (fun _ ↦ x)=0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn x
    have hSum : p.partialSum (n+1) = fun y ↦ p n (fun _ ↦ y) := by
      funext y
      refine Finset.sum_eq_single _ (fun j hj hjn ↦ ?_) (fun h ↦ ?_)
      · have hLe := Finset.mem_range_succ_iff.mp hj
        have hLt := hLe.lt_of_ne hjn
        exact ih j hLt (hLt.trans hn) y
      · exact False.elim (h (Finset.mem_range.mpr (Nat.lt_succ_self _)))
    have hR := hf.isBigO_sub_partialSum_pow (n+1)
    simp only [zero_add,hSum] at hR
    have hN := hF.trans (isBigO_norm_pow_of_le (E:=E) (Nat.succ_le_of_lt hn))
    have hC := hN.sub hR
    have hP : (fun y ↦ p n (fun _ ↦ y)) =O[𝓝 (0:E)] (fun y ↦ ‖y‖^(n+1)) := by
      exact hC.congr_left (fun y ↦ by simp)
    exact hP.continuousMultilinearMap_apply_eq_zero x

theorem exists_ginibreCubicTaylor_and_gradient {f : E → ℝ}
    (hf : ContDiffAt ℝ ⊤ f 0) (hC : f =O[𝓝 (0:E)] (fun x ↦ ‖x‖^3)) :
    ∃ P : E [×3]→L[ℝ] ℝ,
      ((fun x ↦ f x-P (fun _ ↦ x)) =O[𝓝 (0:E)] (fun x ↦ ‖x‖^4)) ∧
      (fderiv ℝ f =O[𝓝 (0:E)] (fun x ↦ ‖x‖^2)) := by
  obtain ⟨p,hp⟩ := hf.analyticAt
  have h0 := apply_eq_zero_of_hasFPowerSeriesAt_isBigO_pow hp hC
  have hSum : p.partialSum 4 = fun x ↦ p 3 (fun _ ↦ x) := by
    funext x
    unfold FormalMultilinearSeries.partialSum
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,h0 0 (by norm_num),
      h0 1 (by norm_num),h0 2 (by norm_num),zero_add]
  refine ⟨p 3,?_,?_⟩
  · simpa only [zero_add,hSum] using hp.isBigO_sub_partialSum_pow 4
  let g := fderiv ℝ f
  have hg0 : g 0=0 := by
    unfold g
    rw [hp.fderiv_eq]
    ext y
    change p 1 (fun _ ↦ y)=0
    exact h0 1 (by norm_num) y
  obtain ⟨s,hs⟩ := hp
  let B := fderiv ℝ g 0
  have hDiag (y : E) : B y y=0 := by
    have h := hs.factorial_smul y 2
    rw [h0 2 (by norm_num),smul_zero,iteratedFDeriv_two_apply] at h
    exact h.symm
  have hSym (y z : E) : B y z=B z y := hf.isSymmSndFDerivAt_of_omega y z
  have hB : B=0 := by
    apply ContinuousLinearMap.ext
    intro y
    apply ContinuousLinearMap.ext
    intro z
    have h := hDiag (y+z)
    simp only [map_add,add_apply,hDiag,zero_add,add_zero,hSym z y] at h
    change B y z=0
    linarith only [h]
  have hg : ContDiffAt ℝ 2 g 0 := (hf.of_le (show (3:WithTop ℕ∞)≤⊤ from le_top)).fderiv_right (by norm_num)
  obtain ⟨C,r,_,hr,hL⟩ := exists_norm_sub_le_sq_of_fderiv_zero hg hB
  apply IsBigO.of_bound C
  filter_upwards [Metric.ball_mem_nhds (0:E) hr] with x hx
  have hx' : ‖x‖<r := by simpa only [Metric.mem_ball,dist_zero_right] using hx
  simpa only [hg0,sub_zero,Real.norm_of_nonneg (sq_nonneg ‖x‖)] using hL x hx'

theorem ginibreCubicPowerSeries_odd (P : E [×3]→L[ℝ] ℝ) (x : E) :
    P (fun _ ↦ -x) = -P (fun _ ↦ x) := by
  simp only [← neg_one_smul ℝ x]
  rw [P.map_smul_univ]
  norm_num [Finset.prod_const,smul_eq_mul]

end NHBandPoisson
