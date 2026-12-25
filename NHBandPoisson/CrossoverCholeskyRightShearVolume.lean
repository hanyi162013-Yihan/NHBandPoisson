module

public import NHBandPoisson.CrossoverCholeskyRightVolume
public import Mathlib.Data.Matrix.Basis

/-! The strict lower coordinates of a Cholesky shear have a
triangular real Jacobian. The log diagonals and their volume density
stay fixed along the shear flow. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "I[" k "]" => FlagLowerEntry k × Fin 2

def crossoverCholeskyRightStrictComplexMatrix {k : ℕ} (H : M[k]) :
    Matrix (FlagLowerEntry k) (FlagLowerEntry k) ℂ :=
  fun p q ↦ if (p.2:Fin k)=q.2 then H q.1 p.1 else 0

def crossoverCholeskyRightStrictMatrix {k : ℕ} (H : M[k]) : Matrix I[k] I[k] ℝ :=
  gaussianComplexMatrixRealification (crossoverCholeskyRightStrictComplexMatrix H)

private theorem crossoverCholeskyRightStrictComplexMatrix_apply_vec {k : ℕ}
    (H X : M[k]) (hX : ∀ i j, i≤j → X i j=0) (p : FlagLowerEntry k) :
    (crossoverCholeskyRightStrictComplexMatrix H).mulVec (fun q ↦ X q.2 q.1) p =
      (X*H) p.2 p.1 := by
  classical
  let i : Fin k := p.2
  let j := p.1
  have h (a : Fin k) :
      (∑ b : {b : Fin k // a<b}, (if i=b.val then H a j else 0)*X b a) = X i a*H a j := by
    by_cases ha : a < i
    · rw [Finset.sum_eq_single (⟨i,ha⟩ : {b : Fin k // a<b})]
      · simp [mul_comm]
      · intro b _ hb
        have hne : i≠b.val := fun he ↦ hb (Subtype.ext he.symm)
        simp [hne]
      · simp
    · rw [hX i a (le_of_not_gt ha),zero_mul]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hne : i≠b.val := fun he ↦ ha (he.symm ▸ b.property)
      simp [hne]
  change (crossoverCholeskyRightStrictComplexMatrix H).mulVec _ p=(X*H) i j
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_sigma,crossoverCholeskyRightStrictComplexMatrix,
    Matrix.mul_apply,← show i=(p.2:Fin k) from rfl,← show j=p.1 from rfl,h]

theorem crossoverCholeskyRightStrictMatrix_apply_vec {k : ℕ} (H X : M[k])
    (hX : ∀ i j, i≤j → X i j=0) :
    (crossoverCholeskyRightStrictMatrix H).mulVec (crossoverCholeskyLowerReadout X) =
      crossoverCholeskyLowerReadout (X*H) := by
  let A := crossoverCholeskyRightStrictComplexMatrix H
  let B : Matrix (FlagLowerEntry k) (Fin 1) ℂ := fun p _ ↦ X p.2 p.1
  let c : Fin 1 × Fin 2 := (0,0)
  have hAB (p : FlagLowerEntry k) : (A*B) p c.1=(X*H) p.2 p.1 :=
    crossoverCholeskyRightStrictComplexMatrix_apply_vec H X hX p
  have hB (p : I[k]) : gaussianComplexMatrixRealification B p c=crossoverCholeskyLowerReadout X p := by
    by_cases hp : p.2=0 <;> simp [gaussianComplexMatrixRealification,B,c,crossoverCholeskyLowerReadout,hp]
  funext p
  calc
    _ = (gaussianComplexMatrixRealification A*gaussianComplexMatrixRealification B) p c := by
      simp only [crossoverCholeskyRightStrictMatrix,A,Matrix.mulVec,dotProduct,Matrix.mul_apply,hB]
    _ = gaussianComplexMatrixRealification (A*B) p c :=
      congrArg (fun N : Matrix _ _ ℝ ↦ N p c) (gaussianComplexMatrixRealification_mul A B).symm
    _ = _ := by
      by_cases hp : p.2=0 <;> simp [gaussianComplexMatrixRealification,c,crossoverCholeskyLowerReadout,hAB,hp]

private def crossoverCholeskyColumnIndex {k : ℕ} (j : Fin k) :
    {p : I[k] // p.1.1=j} ≃ {i : Fin k // j < i}×Fin 2 where
  toFun p := (⟨p.val.1.2.val,lt_of_eq_of_lt p.property.symm p.val.1.2.property⟩,p.val.2)
  invFun q := ⟨(⟨j,q.1⟩,q.2),rfl⟩
  left_inv := by
    rintro ⟨⟨⟨col,row⟩,part⟩,h⟩
    change col=j at h
    subst col
    rfl
  right_inv := fun _ ↦ rfl

theorem det_crossoverCholeskyRightStrictMatrix {k : ℕ} (H : M[k])
    (hH : H.IsLowerTriangular) (s : Fin k→ℝ) (hDiag : ∀ i,H i i=(Real.exp (s i):ℂ)) :
    (crossoverCholeskyRightStrictMatrix H).det=
      Real.exp (∑ j : Fin k,2*((k-1-j.val:ℕ):ℝ)*s j) := by
  classical
  let col (p : I[k]) := p.1.1
  let R := crossoverCholeskyRightStrictMatrix H
  have hBlock : R.BlockTriangular col := by
    intro p q hpq
    have hZero : H q.1.1 p.1.1=0 := hH hpq
    simp [R,crossoverCholeskyRightStrictMatrix,crossoverCholeskyRightStrictComplexMatrix,
      gaussianComplexMatrixRealification,hZero]
  have hDiagBlock (j : Fin k) : R.toSquareBlock col j=Matrix.diagonal (fun _ ↦ Real.exp (s j)) := by
    ext p q
    have hp : p.val.1.1=j := p.property
    have hq : q.val.1.1=j := q.property
    have hEq : p=q ↔ (p.val.1.2:Fin k)=q.val.1.2 ∧ p.val.2=q.val.2 := by
      constructor
      · rintro rfl
        exact ⟨rfl,rfl⟩
      · rintro ⟨hRow,hPart⟩
        rcases p with ⟨⟨⟨pc,pr⟩,pt⟩,hp'⟩
        rcases q with ⟨⟨⟨qc,qr⟩,qt⟩,hq'⟩
        change pc=j at hp'
        change qc=j at hq'
        subst pc qc
        have hr : pr=qr := Subtype.ext hRow
        change pt=qt at hPart
        subst qr qt
        rfl
    change R p.val q.val=Matrix.diagonal (fun _ ↦ Real.exp (s j)) p q
    simp only [R,crossoverCholeskyRightStrictMatrix,crossoverCholeskyRightStrictComplexMatrix,
      gaussianComplexMatrixRealification,Matrix.diagonal_apply,hEq,hp,hq,hDiag]
    by_cases hRow : (p.val.1.2:Fin k)=q.val.1.2 <;> by_cases hPart : p.val.2=q.val.2 <;>
      simp only [hRow,hPart,ite_true,ite_false,true_and,false_and,and_false,
        Complex.ofReal_re,Complex.ofReal_im,Complex.zero_re,Complex.zero_im,neg_zero,ite_self]
  rw [hBlock.det_fintype]
  simp_rw [hDiagBlock,Matrix.det_diagonal,Finset.prod_const,Finset.card_univ]
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hCard : Fintype.card {p // col p=j}=2*(k-1-j.val) := by
    rw [Fintype.card_congr (crossoverCholeskyColumnIndex j),Fintype.card_prod,Fintype.card_fin,
      Fintype.card_subtype,show Finset.univ.filter (j < ·)=Finset.Ioi j by ext i; simp,
      Fin.card_Ioi,mul_comm]
  rw [hCard,← Real.exp_nat_mul]
  push_cast
  rfl

theorem det_crossoverCholeskyRightStrictMatrix_unitDiagonal {k : ℕ} (H : M[k])
    (hH : H.IsLowerTriangular) (hDiag : ∀ i,H i i=1) :
    (crossoverCholeskyRightStrictMatrix H).det=1 := by
  rw [det_crossoverCholeskyRightStrictMatrix H hH (fun _ ↦ 0) (by simpa using hDiag)]
  simp

theorem det_crossoverCholeskyRightStrictMatrix_mul_logVolume {k : ℕ} (H : M[k])
    (hH : H.IsLowerTriangular) (s : Fin k→ℝ) (hDiag : ∀ i,H i i=(Real.exp (s i):ℂ)) :
    (crossoverCholeskyRightStrictMatrix H).det*crossoverCholeskyLogVolume s=
      Real.exp (∑ j : Fin k,2*((k:ℝ)-1-2*(j.val:ℝ))*s j) := by
  rw [det_crossoverCholeskyRightStrictMatrix H hH s hDiag,crossoverCholeskyLogVolume,
    ← Real.exp_add,← sub_eq_add_neg,← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hk : 1≤k := by have hj := j.isLt; omega
  have hj : j.val≤k-1 := by have hj := j.isLt; omega
  rw [Nat.cast_sub hj,Nat.cast_sub hk,Nat.cast_one]
  ring

theorem crossoverCholeskyRightShear_volume_ratio {k : ℕ} (row col : Fin k) (h : col<row)
    (z : ℂ) (s : Fin k→ℝ) (C : Matrix I[k] (Fin k) ℝ) :
    let H := 1+Matrix.single row col z
    (Matrix.fromBlocks 1 0 C (crossoverCholeskyRightStrictMatrix H)).det *
      crossoverCholeskyLogVolume s / crossoverCholeskyLogVolume s=1 := by
  intro H
  have hH : H.IsLowerTriangular := by
    intro a b hab
    change a < b at hab
    simp only [H,Matrix.add_apply,Matrix.one_apply,hab.ne,ite_false,zero_add]
    apply Matrix.single_apply_of_ne
    rintro ⟨rfl,rfl⟩
    exact h.not_gt hab
  have hDiag (i : Fin k) : H i i=1 := by
    simp only [H,Matrix.add_apply,Matrix.one_apply_eq,add_eq_left]
    apply Matrix.single_apply_of_ne
    rintro ⟨rfl,rfl⟩
    exact lt_irrefl _ h
  rw [Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,det_crossoverCholeskyRightStrictMatrix_unitDiagonal H hH hDiag,
    one_mul,one_mul]
  exact div_self (Real.exp_ne_zero _)

theorem hasDerivAt_log_crossoverCholeskyRightShear_volume_ratio {k : ℕ}
    (row col : Fin k) (h : col<row) (z : ℂ) (s : Fin k→ℝ) (C : Matrix I[k] (Fin k) ℝ) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦
      let H := 1+Matrix.single row col ((r:ℂ)*z)
      Real.log ((Matrix.fromBlocks 1 0 C (crossoverCholeskyRightStrictMatrix H)).det *
        crossoverCholeskyLogVolume s / crossoverCholeskyLogVolume s)) 0 t := by
  simp only [crossoverCholeskyRightShear_volume_ratio row col h,Real.log_one]
  exact hasDerivAt_const t 0

end NHBandPoisson
