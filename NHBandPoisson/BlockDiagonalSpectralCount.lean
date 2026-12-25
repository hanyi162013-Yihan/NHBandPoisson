module

public import NHBandPoisson.SpectralDiskCount
public import NHBandPoisson.ScalarSpectrum
public import Mathlib.LinearAlgebra.Matrix.Block

/-! Eigenvalues, counted with multiplicity, add across a disjoint block
decomposition even when the blocks have different sizes. -/

@[expose] public section

open scoped Matrix BigOperators

namespace NHBandPoisson

noncomputable def matrixEigenvalueCount {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (S : Set ℂ) : ℕ := by
  classical
  exact (A.charpoly.roots.filter (·∈S)).card

private theorem multiset_sum_indicator_eq_card_filter (S : Set ℂ) (s : Multiset ℂ) [DecidablePred (·∈S)] :
    (s.map fun z ↦ S.indicator (fun _ ↦ (1:ℝ)) z).sum=(s.filter (·∈S)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    by_cases hz : z∈S <;> simp [hz,ih,add_comm]

theorem matrixEigenvalueCount_band {W ℓ : ℕ} (A : BandMatrix W ℓ) (S : Set ℂ) :
    matrixEigenvalueCount A S=eigenvalueCountIn A S := by
  classical
  apply Nat.cast_injective (R:=ℝ)
  rw [eigenvalueCountIn_cast_eq_sum, sum_orderedEigenvalues_eq_sum_roots,
    multiset_sum_indicator_eq_card_filter]
  rfl

theorem matrixEigenvalueCount_submatrix_equiv {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I I ℂ) (e : J ≃ I) (S : Set ℂ) :
    matrixEigenvalueCount (A.submatrix e e) S=matrixEigenvalueCount A S := by
  classical
  unfold matrixEigenvalueCount
  exact congrArg (fun p : Polynomial ℂ ↦ (p.roots.filter (·∈S)).card)
    (Matrix.charpoly_reindex e.symm A)

private def sigmaBlockFiber {I J : Type*} {B : I → Type*} (e : I ≃ J) (i : I) :
    B i ≃ {p : Σ i,B i // e p.1=e i} where
  toFun x := ⟨⟨i,x⟩,rfl⟩
  invFun p := cast (congrArg B (e.injective p.property)) p.val.2
  left_inv x := rfl
  right_inv := by
    rintro ⟨⟨j,x⟩,h⟩
    have hj : j=i := e.injective h
    subst j
    rfl

set_option maxHeartbeats 800000 in
theorem charpoly_eq_prod_of_sigmaBlocks {I : Type*} [Fintype I] [DecidableEq I]
    {B : I → Type*} [∀ i,Fintype (B i)] [∀ i,DecidableEq (B i)]
    (A : Matrix (Σ i,B i) (Σ i,B i) ℂ) (C : ∀ i,Matrix (B i) (B i) ℂ)
    (hDiag : ∀ i x y,A ⟨i,x⟩ ⟨i,y⟩=C i x y)
    (hOff : ∀ {i j},i≠j → ∀ x y,A ⟨i,x⟩ ⟨j,y⟩=0) :
    A.charpoly=∏ i,(C i).charpoly := by
  let e := Fintype.equivFin I
  let b (p : Σ i,B i) := e p.1
  have hTri : A.charmatrix.BlockTriangular b := by
    rintro ⟨i,x⟩ ⟨j,y⟩ hij
    have hi : i≠j := fun h ↦ (ne_of_gt hij) (congrArg e h)
    have hxy : (⟨i,x⟩ : Σ i,B i)≠⟨j,y⟩ := fun h ↦ hi (congrArg Sigma.fst h)
    rw [Matrix.charmatrix_apply_ne A _ _ hxy,hOff hi x y,map_zero,neg_zero]
  let D (k : Fin (Fintype.card I)) := (A.charmatrix.toSquareBlock b k).det
  have hB (i : I) : D (e i)=(C i).charpoly := by
    let f : B i ≃ {p : Σ i,B i // b p=e i} := sigmaBlockFiber e i
    have he : (A.charmatrix.toSquareBlock b (e i)).submatrix f f=(C i).charmatrix := by
      refine Matrix.ext fun x y ↦ ?_
      change A.charmatrix ⟨i,x⟩ ⟨i,y⟩=(C i).charmatrix x y
      by_cases h : x=y
      · subst y
        rw [Matrix.charmatrix_apply_eq,Matrix.charmatrix_apply_eq,hDiag]
      · have hxy : (⟨i,x⟩ : Σ i,B i)≠⟨i,y⟩ := fun h' ↦ h (eq_of_heq (Sigma.mk.inj_iff.mp h').2)
        rw [Matrix.charmatrix_apply_ne A _ _ hxy,Matrix.charmatrix_apply_ne (C i) _ _ h,hDiag]
    change (A.charmatrix.toSquareBlock b (e i)).det=(C i).charmatrix.det
    rw [← Matrix.det_submatrix_equiv_self f,he]
  change A.charmatrix.det=_
  calc
    _=∏ k,D k := hTri.det_fintype
    _=∏ i,D (e i) := (e.prod_comp D).symm
    _=_ := Finset.prod_congr rfl (fun i _ ↦ hB i)

theorem matrixEigenvalueCount_eq_sum_of_sigmaBlocks {I : Type*} [Fintype I] [DecidableEq I]
    {B : I → Type*} [∀ i,Fintype (B i)] [∀ i,DecidableEq (B i)]
    (A : Matrix (Σ i,B i) (Σ i,B i) ℂ) (C : ∀ i,Matrix (B i) (B i) ℂ)
    (hDiag : ∀ i x y,A ⟨i,x⟩ ⟨i,y⟩=C i x y)
    (hOff : ∀ {i j},i≠j → ∀ x y,A ⟨i,x⟩ ⟨j,y⟩=0) (S : Set ℂ) :
    matrixEigenvalueCount A S=∑ i,matrixEigenvalueCount (C i) S := by
  classical
  unfold matrixEigenvalueCount
  rw [charpoly_eq_prod_of_sigmaBlocks A C hDiag hOff]
  have h (s : Finset I) :
      (((∏ i ∈ s,(C i).charpoly).roots.filter (·∈S)).card)=
        ∑ i ∈ s, (((C i).charpoly.roots.filter (·∈S)).card) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have hc (j : I) : (C j).charpoly≠0 := (C j).charpoly_monic.ne_zero
      rw [Finset.prod_insert hi,Finset.sum_insert hi,
        Polynomial.roots_mul (mul_ne_zero (hc i) (Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hc j))),
        Multiset.filter_add,Multiset.card_add,ih]
  exact h Finset.univ

theorem matrixEigenvalueCount_fromBlocks_zero {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I I ℂ) (B : Matrix J J ℂ) (S : Set ℂ) :
    matrixEigenvalueCount (Matrix.fromBlocks A 0 0 B) S=
      matrixEigenvalueCount A S+matrixEigenvalueCount B S := by
  classical
  unfold matrixEigenvalueCount
  rw [Matrix.charpoly_fromBlocks_zero₂₁,Polynomial.roots_mul
    (mul_ne_zero A.charpoly_monic.ne_zero B.charpoly_monic.ne_zero),Multiset.filter_add,Multiset.card_add]

end NHBandPoisson
