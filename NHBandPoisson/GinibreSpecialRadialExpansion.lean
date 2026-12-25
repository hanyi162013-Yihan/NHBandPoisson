module

public import NHBandPoisson.GinibreSpecialRadialColumns
public import NHBandPoisson.GinibreRadialFieldReplacement
public import Mathlib.LinearAlgebra.Multilinear.Curry

/-! A column expansion groups the special determinant into bounded-degree site monomials. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {L k m : ℕ}
local notation "J" => Fin L
local notation "F" => Fin k
local notation "T" => Fin m
local notation "M" => Matrix F F ℂ
local notation "A" => Matrix T T ℂ
local notation "S" => GinibreDualityFlavorIndex m k
local notation "K" => J × (F × F)
local notation "G" => S ⊕ K

def ginibreSpecialRadialChoiceColumn
    (P : J → Matrix T F ℂ) (Y : J → M) (j : K) : Option (F × F) → G → ℂ
  | none => fun r ↦ if r=Sum.inr j then 1 else 0
  | some (a,b) => fun r ↦ match r with
    | .inl (.inl p) => if p.2=a then -(P j.1 p.1 j.2.1 * Y j.1 b j.2.2) else 0
    | .inl (.inr _) => 0
    | .inr _ => 0

def ginibreSpecialRadialChoicesMatrix (D : A) (z : F → ℂ)
    (P : J → Matrix T F ℂ) (Q : J → Matrix F T ℂ) (B : J → A) (Y y : J → M)
    (θ : K → Option (F × F)) : Matrix G G ℂ :=
  (Matrix.of (Sum.elim
    (fun j (r : G) ↦ ginibreSpecialRadialAugmented (RingHom.id ℂ) D z P Q B
      (fun _ ↦ 0) y r (.inl j))
    (fun j ↦ ginibreSpecialRadialChoiceColumn P Y j (θ j)))).transpose

def ginibreSpecialRadialMonomialSlots (θ : K → Option (F × F)) (i : J) :
    Fin (k*k) → Option (F × F) :=
  fun a ↦ θ (i,finProdFinEquiv.symm a)

private theorem ginibreSpecialRadialAugmented_column_sum
    (D : A) (z : F → ℂ) (P : J → Matrix T F ℂ) (Q : J → Matrix F T ℂ) (B : J → A)
    (R Y y : J → M) (j : K) :
    (fun r ↦ ginibreSpecialRadialAugmented (RingHom.id ℂ) D z P Q B
      (fun i ↦ R i*Y i) y r (.inr j)) =
    ∑ c : Option (F × F), (c.elim 1 (fun a ↦ R j.1 a.1 a.2)) •
      ginibreSpecialRadialChoiceColumn P Y j c := by
  funext r
  simp only [Finset.sum_apply,Pi.smul_apply,Fintype.sum_option]
  rcases r with (p|p) | q
  · simp only [ginibreSpecialRadialAugmented,Matrix.fromBlocks_apply₁₂,ginibreSpecialRadialLeft,
      Matrix.of_apply,RingHom.id_apply,ginibreSpecialRadialChoiceColumn,reduceCtorEq,ite_false,
      Option.elim_none,Option.elim_some,smul_eq_mul,mul_zero,zero_add,Fintype.sum_prod_type,
      mul_ite,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [Matrix.mul_apply,Finset.mul_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    ring
  · simp [ginibreSpecialRadialAugmented,ginibreSpecialRadialLeft,ginibreSpecialRadialChoiceColumn]
  · simp [ginibreSpecialRadialAugmented,ginibreSpecialRadialChoiceColumn,Matrix.one_apply]

/-- Expanding only the auxiliary columns gives a bounded number of entry factors at each site. -/
theorem det_ginibreFormalSpecialMatrix_radial_monomials
    (D : A) (z : F → ℂ) (P : J → Matrix T F ℂ) (Q : J → Matrix F T ℂ) (B : J → A) (R Y y : J → M) :
    (ginibreFormalSpecialMatrix (RingHom.id ℂ) D z (fun i ↦ P i*Q i) B
      (fun i ↦ R i*Y i) y).det =
      ∑ θ : K → Option (F × F), (ginibreSpecialRadialChoicesMatrix D z P Q B Y y θ).det *
        ∏ i, ginibreRadialMonomial (ginibreSpecialRadialMonomialSlots θ i) (R i) := by
  classical
  let H := ginibreSpecialRadialAugmented (RingHom.id ℂ) D z P Q B (fun i ↦ R i*Y i) y
  let u (j : S) (r : G) := ginibreSpecialRadialAugmented (RingHom.id ℂ) D z P Q B
    (fun _ ↦ 0) y r (.inl j)
  let v (j : K) (c : Option (F × F)) := ginibreSpecialRadialChoiceColumn P Y j c
  let α (j : K) (c : Option (F × F)) := c.elim 1 (fun a ↦ R j.1 a.1 a.2)
  let det := (Matrix.detRowAlternating (n:=G) (R:=ℂ)).toMultilinearMap.currySum u
  have hH : H.transpose = Matrix.of (Sum.elim u (fun j ↦ ∑ c, α j c • v j c)) := by
    ext j r
    rcases j with j | j
    · rcases r with r | r <;> rfl
    · exact congrFun (ginibreSpecialRadialAugmented_column_sum D z P Q B R Y y j) r
  rw [← det_ginibreSpecialRadialAugmented,← Matrix.det_transpose H,hH]
  change det (fun j ↦ ∑ c, α j c • v j c) = _
  rw [det.map_sum]
  apply Finset.sum_congr rfl
  intro θ _
  rw [det.map_smul_univ]
  have hCoeff : det (fun j ↦ v j (θ j)) =
      (ginibreSpecialRadialChoicesMatrix D z P Q B Y y θ).det := by
    rw [← Matrix.det_transpose (ginibreSpecialRadialChoicesMatrix D z P Q B Y y θ)]
    simp only [ginibreSpecialRadialChoicesMatrix,Matrix.transpose_transpose]
    rfl
  rw [hCoeff,smul_eq_mul,mul_comm]
  congr 1
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  unfold ginibreRadialMonomial ginibreSpecialRadialMonomialSlots
  exact Fintype.prod_equiv finProdFinEquiv _ _ (fun a ↦ by
    simp only [α,Equiv.symm_apply_apply])

theorem card_ginibreSpecialRadialChoices :
    Fintype.card (K → Option (F × F)) = (k*k+1)^(L*(k*k)) := by
  simp

end NHBandPoisson
