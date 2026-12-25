module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The exact determinant of the cyclic linear angular filter. -/

@[expose] public noncomputable section

open Matrix Equiv
open scoped BigOperators Kronecker

namespace NHBandPoisson

def ginibreCyclicFilterMatrix (n : ℕ) (β₀ β₁ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (if i=j then β₁ else 0)+(if i=finRotate n j then β₀ else 0)

private theorem ginibreCyclicPerm_eq_one_or_rotate {n : ℕ} (hn : 2≤n) (σ : Perm (Fin n))
    (hσ : ∀ i, σ i=i ∨ σ i=finRotate n i) :
    σ=1 ∨ σ=finRotate n := by
  let τ := finRotate n
  have hτ (i : Fin n) : τ i≠i := by
    have h : i ∈ (finRotate n).support := by rw [support_finRotate_of_le hn]; exact Finset.mem_univ _
    exact Perm.mem_support.mp h
  by_cases h : σ=1
  · exact Or.inl h
  · apply Or.inr
    have hExists : ∃ i, σ i≠i := by
      by_contra! hAll
      exact h (Equiv.ext hAll)
    obtain ⟨i,hi⟩ := hExists
    have hMove : σ i=τ i := (hσ i).resolve_left hi
    have hNext (j : Fin n) (hj : σ j=τ j) : σ (τ j)=τ (τ j) := by
      apply (hσ (τ j)).resolve_left
      intro hFix
      exact hτ j (σ.injective (hFix.trans hj.symm))
    have hIter (m : ℕ) : σ ((τ^m) i)=τ ((τ^m) i) := by
      induction m with
      | zero => simpa using hMove
      | succ m ih => rw [pow_succ',Perm.mul_apply]; exact hNext _ ih
    apply Equiv.ext
    intro j
    obtain ⟨m,hm⟩ := (isCycle_finRotate_of_le hn).exists_pow_eq (hτ i) (hτ j)
    change (τ^m) i=j at hm
    exact hm ▸ hIter m

theorem det_ginibreCyclicFilterMatrix (l : ℕ) (β₀ β₁ : ℝ) :
    (ginibreCyclicFilterMatrix (l+1) β₀ β₁).det = β₁^(l+1)-(-β₀)^(l+1) := by
  cases l with
  | zero =>
    let : Unique (Fin (0+1)) := ⟨⟨0⟩,fun i ↦ Fin.ext (by have := i.isLt; omega)⟩
    rw [Matrix.det_unique]
    simp [ginibreCyclicFilterMatrix]
  | succ l =>
    let n := l+2
    let τ := finRotate n
    let A := ginibreCyclicFilterMatrix n β₀ β₁
    have hn : 2≤n := by dsimp [n]; omega
    have hτ (i : Fin n) : τ i≠i := by
      have h : i ∈ (finRotate n).support := by rw [support_finRotate_of_le hn]; exact Finset.mem_univ _
      exact Perm.mem_support.mp h
    let f (σ : Perm (Fin n)) := Perm.sign σ • ∏ i, A (σ i) i
    have hSupp : ∀ σ ∈ Finset.univ, σ ∉ ({1,τ} : Finset (Perm (Fin n))) → f σ=0 := by
      intro σ _ hσ
      have hMiss : ∃ i, σ i≠i ∧ σ i≠τ i := by
        by_contra! hAll
        exact hσ (Finset.mem_insert.mpr (by
          rcases ginibreCyclicPerm_eq_one_or_rotate hn σ (fun j ↦ or_iff_not_imp_left.mpr (hAll j)) with h|h
          · exact Or.inl h
          · exact Or.inr (Finset.mem_singleton.mpr h)))
      obtain ⟨i,hi,hj⟩ := hMiss
      have hZero : A (σ i) i=0 := by
        change (if σ i=i then β₁ else 0)+(if σ i=τ i then β₀ else 0)=0
        rw [ite_eq_right hi,ite_eq_right hj,add_zero]
      have hProd : (∏ j, A (σ j) j)=0 := Finset.prod_eq_zero (Finset.mem_univ i) hZero
      unfold f
      rw [hProd,smul_zero]
    have hSum := Finset.sum_subset (f:=f)
      (Finset.subset_univ ({1,τ} : Finset (Perm (Fin n)))) hSupp
    have hNe : (1 : Perm (Fin n))≠τ := by
      intro h
      exact hτ 0 (congrArg (fun σ : Perm (Fin n) ↦ σ 0) h).symm
    have hF₁ : f 1=β₁^n := by
      unfold f
      simp only [map_one,one_smul,Perm.one_apply]
      have hDiag (i : Fin n) : A i i=β₁ := by
        change (if i=i then β₁ else 0)+(if i=τ i then β₀ else 0)=β₁
        rw [ite_eq_left rfl,ite_eq_right (hτ i).symm,add_zero]
      simp only [hDiag,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    have hFτ : f τ=(-1:ℝ)^(n-1)*β₀^n := by
      unfold f
      have hOff (i : Fin n) : A (τ i) i=β₀ := by
        change (if τ i=i then β₁ else 0)+(if τ i=τ i then β₀ else 0)=β₀
        rw [ite_eq_right (hτ i),ite_eq_left rfl,zero_add]
      simp only [hOff,Finset.prod_const,Finset.card_univ,Fintype.card_fin,τ,sign_finRotate]
      simp [Units.smul_def,zsmul_eq_mul]
    change A.det=β₁^n-(-β₀)^n
    rw [Matrix.det_apply,← hSum,Finset.sum_pair hNe,hF₁,hFτ]
    have hNeg : (-β₀)^n=-((-1:ℝ)^(n-1)*β₀^n) := by
      rw [neg_eq_neg_one_mul,mul_pow]
      conv_lhs => rw [show n=n-1+1 by omega,pow_succ]
      rw [show n-1+1=n by omega]
      ring
    rw [hNeg,sub_neg_eq_add]

theorem det_ginibreCyclicFilterMatrix_real_coordinates (l k : ℕ) (β₀ β₁ : ℝ) :
    ((ginibreCyclicFilterMatrix (l+1) β₀ β₁) ⊗ₖ
      (1 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ)).det =
        (β₁^(l+1)-(-β₀)^(l+1))^(k*k) := by
  rw [Matrix.det_kronecker,Matrix.det_one,one_pow,mul_one,det_ginibreCyclicFilterMatrix,
    Fintype.card_prod,Fintype.card_fin]

end NHBandPoisson
