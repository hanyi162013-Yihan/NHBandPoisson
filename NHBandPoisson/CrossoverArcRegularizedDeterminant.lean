module

public import NHBandPoisson.CrossoverFiniteCausalBorder
public import NHBandPoisson.GinibreDeterminantTraceBound
public import Mathlib.Analysis.Complex.Liouville

/-! Dimension-independent continuity of the regularized determinant
in the Hilbert--Schmidt size used for the mixed spatial source. -/

@[expose] public noncomputable section

open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

theorem norm_crossoverFiniteDet₂_le (A : M) :
    ‖crossoverFiniteDet₂ A‖≤Real.exp (ginibreComplexFrobeniusSq A/2) := by
  unfold crossoverFiniteDet₂
  rw [norm_mul,Complex.norm_exp,Complex.neg_re]
  refine (mul_le_mul_of_nonneg_right (norm_det_one_add_le_exp_ginibreTraceFrobenius A)
    (Real.exp_nonneg _)).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

omit [DecidableEq I] in
private theorem crossoverComplexFrobeniusSq_smul (z : ℂ) (A : M) :
    ginibreComplexFrobeniusSq (z • A)=‖z‖^2*ginibreComplexFrobeniusSq A := by
  simp only [ginibreComplexFrobeniusSq,Matrix.smul_apply,smul_eq_mul,norm_mul,mul_pow,Finset.mul_sum]

omit [DecidableEq I] in
private theorem crossoverComplexFrobeniusSq_pos {A : M} (hA : A≠0) :
    0<ginibreComplexFrobeniusSq A := by
  obtain ⟨i,j,hij⟩ : ∃ i j, A i j≠0 := by
    by_contra! h
    apply hA
    ext i j
    exact h i j
  unfold ginibreComplexFrobeniusSq
  calc
    0 < ‖A i j‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hij)
    _ ≤ ∑ p : I, ‖A p j‖^2 := Finset.single_le_sum (f:=fun p : I ↦ ‖A p j‖^2)
      (fun p _ ↦ sq_nonneg _) (Finset.mem_univ i)
    _ ≤ ∑ q : I, ∑ p : I, ‖A p q‖^2 :=
      Finset.single_le_sum (f:=fun q : I ↦ ∑ p : I, ‖A p q‖^2)
        (fun q _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)

set_option maxHeartbeats 900000 in
theorem norm_crossoverFiniteDet₂_sub_le (A B : M) :
    ‖crossoverFiniteDet₂ B-crossoverFiniteDet₂ A‖≤
      Real.exp (2*(ginibreComplexFrobeniusSq A+ginibreComplexFrobeniusSq B)+1)*
        Real.sqrt (ginibreComplexFrobeniusSq (B-A)) := by
  by_cases hAB : B=A
  · subst B
    simp [ginibreComplexFrobeniusSq]
  let Δ := B-A
  let h := Real.sqrt (ginibreComplexFrobeniusSq Δ)
  let C := Real.exp (2*(ginibreComplexFrobeniusSq A+ginibreComplexFrobeniusSq B)+1)
  have hh : 0<h := Real.sqrt_pos.2 (crossoverComplexFrobeniusSq_pos (sub_ne_zero.mpr hAB))
  have hSq : h^2=ginibreComplexFrobeniusSq Δ := Real.sq_sqrt (ginibreComplexFrobeniusSq_nonneg _)
  let f (z : ℂ) := crossoverFiniteDet₂ (A+z • Δ)
  have hDiff : Differentiable ℂ f := by
    unfold f crossoverFiniteDet₂
    have hDet : Differentiable ℂ (fun z : ℂ ↦ ((1:M)+(A+z • Δ)).det) := by
      simp only [Matrix.det_apply',Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
      exact Differentiable.fun_sum fun p _ ↦ (Differentiable.fun_finsetProd fun j _ ↦
        (differentiable_const _).add ((differentiable_const _).add
          (differentiable_id.mul_const (Δ (p j) j)))).const_mul _
    have hTrace : Differentiable ℂ (fun z : ℂ ↦ (A+z • Δ).trace) := by
      simp only [Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
      exact (differentiable_const _).add (differentiable_id.mul_const _)
    exact hDet.mul hTrace.neg.cexp
  have hCircle (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (z : ℂ) (hz : z∈Metric.sphere (t:ℂ) h⁻¹) :
      ‖f z‖≤C := by
    let C₀ := ((1-t:ℝ):ℂ) • A+(t:ℂ) • B
    let C₁ := (z-(t:ℂ)) • Δ
    have hF : A+z • Δ=C₀+C₁ := by
      unfold C₀ C₁ Δ
      push_cast
      simp only [sub_smul,smul_sub,one_smul]
      abel
    have ht₀ : ‖(1-t:ℝ)‖≤1 := by
      rw [Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
      linarith [ht.1]
    have ht₁ : ‖t‖≤1 := by rw [Real.norm_of_nonneg ht.1]; exact ht.2
    have hC₀ : ginibreComplexFrobeniusSq C₀≤
        2*(ginibreComplexFrobeniusSq A+ginibreComplexFrobeniusSq B) := by
      unfold C₀
      apply (ginibreComplexFrobeniusSq_add_le _ _).trans
      rw [crossoverComplexFrobeniusSq_smul,crossoverComplexFrobeniusSq_smul,
        Complex.norm_real,Complex.norm_real]
      have h₁ : ‖(1-t:ℝ)‖^2≤1 := by
        simpa using pow_le_pow_left₀ (norm_nonneg _) ht₀ 2
      have h₂ : ‖t‖^2≤1 := by
        simpa using pow_le_pow_left₀ (norm_nonneg _) ht₁ 2
      gcongr
      · exact mul_le_of_le_one_left (ginibreComplexFrobeniusSq_nonneg _) h₁
      · exact mul_le_of_le_one_left (ginibreComplexFrobeniusSq_nonneg _) h₂
    have hC₁ : ginibreComplexFrobeniusSq C₁=1 := by
      have hz' : ‖z-(t:ℂ)‖=h⁻¹ := by simpa only [Metric.mem_sphere,dist_eq_norm] using hz
      unfold C₁
      rw [crossoverComplexFrobeniusSq_smul,hz',← hSq,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hh.ne')]
    have hBound := (ginibreComplexFrobeniusSq_add_le C₀ C₁).trans
      (mul_le_mul_of_nonneg_left (add_le_add hC₀ hC₁.le) (by norm_num))
    unfold f C
    rw [hF]
    refine (norm_crossoverFiniteDet₂_le _).trans (Real.exp_le_exp.mpr ?_)
    linarith
  have hDeriv (t : ℝ) (ht : t∈Ico (0:ℝ) 1) : ‖deriv f (t:ℂ)‖≤C*h := by
    simpa only [div_inv_eq_mul] using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (inv_pos.mpr hh) hDiff.diffContOnCl (hCircle t ⟨ht.1,ht.2.le⟩)
  have hResult := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f:=fun t : ℝ ↦ f (t:ℂ)) (fun t _ ↦ ((hDiff (t:ℂ)).hasDerivAt.comp_ofReal).hasDerivWithinAt)
    hDeriv
  have h0 : f (0:ℝ)=crossoverFiniteDet₂ A := by simp [f]
  have h1 : f (1:ℝ)=crossoverFiniteDet₂ B := by
    simp [f,Δ]
  simpa only [h0,h1] using hResult

end NHBandPoisson
