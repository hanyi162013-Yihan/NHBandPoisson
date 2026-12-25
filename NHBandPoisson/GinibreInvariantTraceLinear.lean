module

public import NHBandPoisson.GinibreScalarAugmentedGauge
public import Mathlib.Data.Matrix.Basis

/-! Diagonal signs kill the off-diagonal values of an invariant linear
functional, and permutations identify its diagonal coefficients. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate

namespace NHBandPoisson

variable {I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℝ V]
local notation "M" => Matrix I I ℂ

def ginibreDiagonalSign (i : I) : M :=
  Matrix.diagonal fun j ↦ if j=i then -1 else 1

theorem ginibreDiagonalSign_mul_single_mul_of_ne {i j : I} (hij : i≠j) (z : ℂ) :
    ginibreDiagonalSign i*Matrix.single i j z*ginibreDiagonalSign i = -Matrix.single i j z := by
  ext a b
  unfold ginibreDiagonalSign
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases ha : i=a
  · subst a
    by_cases hb : j=b
    · subst b
      simp [Matrix.single,hij.symm]
    · simp [Matrix.single,hb]
  · simp [Matrix.single,ha]

theorem ginibreDiagonalSign_mem_unitaryGroup (i : I) :
    ginibreDiagonalSign i∈Matrix.unitaryGroup I ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (ginibreDiagonalSign i)ᴴ * ginibreDiagonalSign i=1
  unfold ginibreDiagonalSign
  rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  ext a b
  by_cases h : a=b
  · subst b
    by_cases hi : a=i <;> simp [hi]
  · simp [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]

theorem ginibreLinearMap_apply_single_eq_zero_of_sign (F : M →ₗ[ℝ] V)
    (hF : ∀ i A, F (ginibreDiagonalSign i*A*ginibreDiagonalSign i)=F A)
    {i j : I} (hij : i≠j) (z : ℂ) :
    F (Matrix.single i j z)=0 := by
  have h := hF i (Matrix.single i j z)
  rw [ginibreDiagonalSign_mul_single_mul_of_ne hij,map_neg] at h
  have h₂ : (2:ℝ) • F (Matrix.single i j z)=0 := by
    rw [two_smul]
    exact (congrArg (fun v ↦ v+F (Matrix.single i j z)) h.symm).trans (neg_add_cancel _)
  have hh := congrArg (fun v : V ↦ ((2:ℝ)⁻¹) • v) h₂
  simpa only [smul_smul,inv_mul_cancel₀ (by norm_num : (2:ℝ)≠0),one_smul,smul_zero] using hh

omit [Fintype I] in
private theorem ginibreSingle_submatrix_swap (i j : I) (z : ℂ) :
    (Matrix.single i i z).submatrix (Equiv.swap i j) (Equiv.swap i j)=Matrix.single j j z := by
  ext a b
  have h (t : I) : i=Equiv.swap i j t ↔ j=t := by
    have h' : Equiv.swap i j j=i := Equiv.swap_apply_right _ _
    calc
      _ ↔ Equiv.swap i j j=Equiv.swap i j t := by rw [h']
      _ ↔ _ := (Equiv.swap i j).injective.eq_iff
  simp [Matrix.submatrix_apply,Matrix.single,h]

omit [Fintype I] in
private theorem ginibreHermitian_single_diag (A : M) (hA : A.IsHermitian) (i : I) :
    Matrix.single i i (A i i)=(A i i).re • Matrix.single i i (1:ℂ) := by
  have h := hA.apply i i
  have hi := congrArg Complex.im h
  change (conj (A i i)).im=(A i i).im at hi
  rw [Complex.conj_im] at hi
  have hr : A i i=((A i i).re:ℂ) := by
    apply Complex.ext
    · simp
    · rw [Complex.ofReal_im]
      linarith only [hi]
  rw [Matrix.smul_single]
  apply congrArg (Matrix.single i i)
  rw [Complex.real_smul,mul_one]
  exact hr

theorem ginibreLinearMap_eq_trace_smul_of_invariant [Nonempty I] (F : M →ₗ[ℝ] V)
    (hSign : ∀ i A, F (ginibreDiagonalSign i*A*ginibreDiagonalSign i)=F A)
    (hPerm : ∀ e : Equiv.Perm I, ∀ A, F (A.submatrix e e)=F A) :
    ∃ c : V, ∀ A : M, A.IsHermitian → F A=A.trace.re • c := by
  let i₀ : I := Classical.choice inferInstance
  let c := F (Matrix.single i₀ i₀ (1:ℂ))
  refine ⟨c,?_⟩
  intro A hA
  have hd (i : I) : F (Matrix.single i i (1:ℂ))=c := by
    have h := hPerm (Equiv.swap i₀ i) (Matrix.single i₀ i₀ 1)
    rwa [ginibreSingle_submatrix_swap] at h
  have hEntry (i j : I) : F (Matrix.single i j (A i j)) =
      if i=j then (A i i).re • c else 0 := by
    by_cases hij : i=j
    · subst j
      rw [ite_eq_left rfl,ginibreHermitian_single_diag A hA,map_smul,hd]
    · rw [ite_eq_right hij,ginibreLinearMap_apply_single_eq_zero_of_sign F hSign hij]
  calc
    F A = ∑ i : I, ∑ j : I, F (Matrix.single i j (A i j)) := by
      have h := congrArg (fun B : M ↦ F B) (Matrix.matrix_eq_sum_single A)
      simpa only [map_sum] using h
    _ = ∑ i : I, (A i i).re • c := by
      simp_rw [hEntry]
      apply Finset.sum_congr rfl
      intro i _
      simp
    _ = _ := by rw [Matrix.trace,Complex.re_sum,Finset.sum_smul]; rfl

end NHBandPoisson
