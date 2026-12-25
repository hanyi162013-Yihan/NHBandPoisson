module

public import NHBandPoisson.CrossoverArcCausalOuterResponse
public import NHBandPoisson.CrossoverRankOneNormalMinor

/-! Reversing the lower strict cut adds a diagonal error and a rank-one
term in the span of the reciprocal border column. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

theorem det_fromBlocks_add_rightBorder_mul {I N : Type*}
    [Fintype I] [DecidableEq I] [Fintype N] [DecidableEq N]
    (A : Matrix I I ℂ) (P : Matrix I N ℂ) (R Q : Matrix N I ℂ) :
    (Matrix.fromBlocks (A+P*Q) P R (0:Matrix N N ℂ)).det=
      (Matrix.fromBlocks A P R (0:Matrix N N ℂ)).det := by
  let D := Matrix.fromBlocks (1:Matrix I I ℂ) 0 Q (1:Matrix N N ℂ)
  have h : Matrix.fromBlocks A P R (0:Matrix N N ℂ)*D=
      Matrix.fromBlocks (A+P*Q) P R (0:Matrix N N ℂ) := by
    simp [D,Matrix.fromBlocks_multiply]
  rw [← h,Matrix.det_mul]
  simp [D]

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix J J ℂ
local notation "S" => J⊕J
local notation "N" => Unit⊕Unit

def crossoverArcForwardCausalOuter (v f : J→ℂ) : M :=
  Matrix.diagonal v*crossoverStaircaseMinor (id:J→J) id*Matrix.diagonal f

theorem neg_crossoverArcCausalOuter_eq_forward_add_diagonal_sub_outer (v f : J→ℂ) :
    -crossoverArcCausalOuter v f=crossoverArcForwardCausalOuter v f+
      Matrix.diagonal (fun i ↦ v i*f i)-Matrix.of (fun i j ↦ v i*f j) := by
  ext i j
  simp only [crossoverArcForwardCausalOuter,crossoverArcCausalOuter,Matrix.neg_apply,Matrix.add_apply,
    Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.transpose_apply,
    crossoverStaircaseMinor,id_eq,Matrix.diagonal_apply,Matrix.of_apply]
  rcases lt_trichotomy i j with h|rfl|h
  · simp [h,ne_of_lt h,not_lt_of_ge h.le]
  · simp
  · simp [h,ne_of_gt h,not_lt_of_ge h.le]

theorem det_crossoverArcWeightedBorder_reverse_lowerCut
    (A : Matrix S S ℂ) (p v f : J→ℂ) (R : Matrix N S ℂ) :
    let P := crossoverPairedNormalColumns p v
    let Z := Matrix.diagonal (fun i ↦ v i*f i)
    (Matrix.fromBlocks (A+Matrix.fromBlocks (0:M) 0 (-crossoverArcCausalOuter v f) 0)
      P R (0:Matrix N N ℂ)).det=
    (Matrix.fromBlocks (A+Matrix.fromBlocks (0:M) 0 (crossoverArcForwardCausalOuter v f+Z) 0)
      P R (0:Matrix N N ℂ)).det := by
  intro P Z
  let Q : Matrix N S ℂ := Matrix.fromBlocks 0 0 (-Matrix.of (fun _ j ↦ f j):Matrix Unit J ℂ) 0
  have hQ : P*Q=Matrix.fromBlocks (0:M) 0 (-Matrix.of (fun i j ↦ v i*f j)) 0 := by
    simp only [P,crossoverPairedNormalColumns,Q,Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,
      add_zero,zero_add,Matrix.mul_neg,neg_zero]
    congr 1
    apply congrArg Neg.neg
    ext i j
    change (∑ _ : Unit,v i*f j)=v i*f j
    simp
  let B := A+Matrix.fromBlocks (0:M) 0 (crossoverArcForwardCausalOuter v f+Z) 0
  have hB : A+Matrix.fromBlocks (0:M) 0 (-crossoverArcCausalOuter v f) 0=B+P*Q := by
    rw [neg_crossoverArcCausalOuter_eq_forward_add_diagonal_sub_outer,hQ]
    unfold B Z
    rw [add_assoc,Matrix.fromBlocks_add]
    simp only [zero_add,sub_eq_add_neg]
  rw [hB,det_fromBlocks_add_rightBorder_mul]

theorem ginibreComplexFrobeniusSq_crossoverArcCutReversalDiagonal_le
    (v f : J→ℂ) {V F : ℝ} (hV : ∀ i,‖v i‖≤V) (hF : ∀ i,‖f i‖≤F) :
    ginibreComplexFrobeniusSq (Matrix.diagonal (fun i ↦ v i*f i))≤(l+1:ℝ)*V^2*F^2 := by
  unfold ginibreComplexFrobeniusSq
  have h (i j : J) : ‖(Matrix.diagonal (fun k ↦ v k*f k)) i j‖^2≤(if i=j then V^2*F^2 else 0) := by
    by_cases hij : i=j
    · subst j
      rw [Matrix.diagonal_apply_eq,ite_eq_left rfl,norm_mul,mul_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hV i) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (hF i) 2) (sq_nonneg _) (sq_nonneg _)
    · simp [hij]
  refine (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ h i j).trans_eq ?_
  simp [Nat.cast_succ,mul_assoc]

end NHBandPoisson
