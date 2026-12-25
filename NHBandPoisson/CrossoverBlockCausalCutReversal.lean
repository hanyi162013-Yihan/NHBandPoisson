module

public import NHBandPoisson.CrossoverArcCausalCutReversal

/-! The lower cut can be reversed in any fixed internal rank. Its
whole-space part lies in the normal border, and the diagonal part
has zero augmented trace and a small squared Hilbert–Schmidt norm. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {L : ℕ} {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
local notation "J" => Fin L
local notation "A" => J×I
local notation "M" => Matrix A A ℂ
local notation "S" => A⊕A
local notation "N" => K⊕K

def crossoverBlockCausalOuter (V : J→Matrix I K ℂ) (F : J→Matrix K I ℂ) : M :=
  fun i j ↦ if j.1 < i.1 then (V i.1*F j.1) i.2 j.2 else 0

def crossoverBlockAntiCausalOuter (V : J→Matrix I K ℂ) (F : J→Matrix K I ℂ) : M :=
  fun i j ↦ if i.1 < j.1 then (V i.1*F j.1) i.2 j.2 else 0

def crossoverBlockCausalOuterDiagonal (V : J→Matrix I K ℂ) (F : J→Matrix K I ℂ) : M :=
  fun i j ↦ if i.1=j.1 then (V i.1*F j.1) i.2 j.2 else 0

def crossoverBlockCausalOuterLeft (V : J→Matrix I K ℂ) : Matrix A K ℂ :=
  fun i ↦ V i.1 i.2

def crossoverBlockCausalOuterRight (F : J→Matrix K I ℂ) : Matrix K A ℂ :=
  fun q j ↦ F j.1 q j.2

theorem neg_crossoverBlockAntiCausalOuter_eq (V : J→Matrix I K ℂ) (F : J→Matrix K I ℂ) :
    -crossoverBlockAntiCausalOuter V F=crossoverBlockCausalOuter V F+
      crossoverBlockCausalOuterDiagonal V F-crossoverBlockCausalOuterLeft V*crossoverBlockCausalOuterRight F := by
  ext i j
  simp only [Matrix.neg_apply,Matrix.sub_apply,Matrix.add_apply,Matrix.mul_apply,
    crossoverBlockCausalOuter,crossoverBlockAntiCausalOuter,crossoverBlockCausalOuterDiagonal,
    crossoverBlockCausalOuterLeft,crossoverBlockCausalOuterRight]
  rcases lt_trichotomy i.1 j.1 with h|h|h
  · simp only [ite_eq_left h,ite_eq_right (ne_of_lt h),ite_eq_right (not_lt_of_ge h.le),zero_add,zero_sub]
  · simp only [ite_eq_left h,ite_eq_right (not_lt_of_ge h.ge),ite_eq_right (not_lt_of_ge h.le),
      neg_zero,zero_add,sub_self]
  · simp only [ite_eq_left h,ite_eq_right (ne_of_gt h),ite_eq_right (not_lt_of_ge h.le),neg_zero,add_zero,sub_self]

theorem det_crossoverBlockWeightedBorder_reverse_lowerCut
    (B : Matrix S S ℂ) (P : Matrix A K ℂ) (V : J→Matrix I K ℂ) (F : J→Matrix K I ℂ)
    (E : Matrix N S ℂ) :
    let D := Matrix.fromBlocks P 0 0 (crossoverBlockCausalOuterLeft V)
    let Z := crossoverBlockCausalOuterDiagonal V F
    (Matrix.fromBlocks (B+Matrix.fromBlocks (0:M) 0 (-crossoverBlockAntiCausalOuter V F) 0)
      D E (0:Matrix N N ℂ)).det=
    (Matrix.fromBlocks (B+Matrix.fromBlocks (0:M) 0 (crossoverBlockCausalOuter V F+Z) 0)
      D E (0:Matrix N N ℂ)).det := by
  intro D Z
  let Q : Matrix N S ℂ := Matrix.fromBlocks 0 0 (-crossoverBlockCausalOuterRight F) 0
  have hQ : D*Q=Matrix.fromBlocks (0:M) 0
      (-(crossoverBlockCausalOuterLeft V*crossoverBlockCausalOuterRight F)) 0 := by
    simp only [D,Q,Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,
      Matrix.mul_neg,neg_zero]
  let B₀ := B+Matrix.fromBlocks (0:M) 0 (crossoverBlockCausalOuter V F+Z) 0
  have hB : B+Matrix.fromBlocks (0:M) 0 (-crossoverBlockAntiCausalOuter V F) 0=B₀+D*Q := by
    rw [neg_crossoverBlockAntiCausalOuter_eq,hQ]
    unfold B₀ Z
    rw [add_assoc,Matrix.fromBlocks_add]
    simp only [zero_add,sub_eq_add_neg]
  rw [hB,det_fromBlocks_add_rightBorder_mul]

theorem trace_crossoverBlockCausalReversalDiagonal (V : J→Matrix I K ℂ) (F : J→Matrix K I ℂ) :
    (Matrix.fromBlocks (0:M) 0 (crossoverBlockCausalOuterDiagonal V F) 0).trace=0 := by
  simp only [Matrix.trace,Matrix.diag, Fintype.sum_sum_type,Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,Finset.sum_const_zero,add_zero]

theorem ginibreComplexFrobeniusSq_crossoverBlockCausalReversalDiagonal_le
    (V : J→Matrix I K ℂ) (F : J→Matrix K I ℂ) {C : ℝ} (hC : 0≤C)
    (hB : ∀ i a b,‖(V i*F i) a b‖≤C) :
    ginibreComplexFrobeniusSq (crossoverBlockCausalOuterDiagonal V F)≤
      (L:ℝ)*(Fintype.card I:ℝ)^2*C^2 := by
  unfold ginibreComplexFrobeniusSq
  have h (i j : A) : ‖crossoverBlockCausalOuterDiagonal V F i j‖^2≤
      if i.1=j.1 then C^2 else 0 := by
    by_cases h₀ : i.1=j.1
    · simp only [crossoverBlockCausalOuterDiagonal,h₀,ite_true]
      exact pow_le_pow_left₀ (norm_nonneg _) (hB _ _ _) _
    · simp only [crossoverBlockCausalOuterDiagonal,ite_eq_right h₀,norm_zero,zero_pow (by decide : (2:ℕ)≠0),le_rfl]
  refine (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ h i j).trans_eq ?_
  simp only [Fintype.sum_prod_type]
  have hInner (j : J) :
      (∑ i : J, ∑ _ : I, if i=j then C^2 else 0)=(Fintype.card I:ℝ)*C^2 := by
    simp [Finset.sum_const,nsmul_eq_mul]
  simp_rw [hInner]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin]
  ring

end NHBandPoisson
