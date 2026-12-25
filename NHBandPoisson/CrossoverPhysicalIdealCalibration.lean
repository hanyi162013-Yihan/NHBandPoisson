module

public import NHBandPoisson.CrossoverPhysicalBalancedNormals
public import NHBandPoisson.CrossoverBalancedDiagonalError
public import NHBandPoisson.CrossoverArcCanonicalBorderError

/-! Comparison with the physical normal scaling and the exact effect
of reversing the lower causal cut. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "P" => F×F
local notation "I" => J×P
local notation "N" => P⊕P
local notation "H" => Matrix P P ℂ
local notation "A" => Matrix (I⊕I) (I⊕I) ℂ
local notation "M" => Matrix F F ℂ
local notation "S" => Matrix (N⊕(I⊕I)) (N⊕(I⊕I)) ℂ
local notation "U" => ComplexUnitary F

def crossoverBalancedPhysicalOutput (P₀ Q₀ : J→H) : Matrix N (I⊕I) ℂ :=
  ginibreRingFrameNormalScale l •
    Matrix.fromBlocks (crossoverBlockCausalOuterRight P₀) 0 0 (crossoverBlockCausalOuterRight Q₀)

def crossoverIdealBalancedPhysical (K : A) (P₀ Q₀ : J→H) : S :=
  Matrix.fromBlocks (-(1:Matrix N N ℂ)) (crossoverBalancedPhysicalOutput P₀ Q₀)
    (ginibreRingFrameNormalScale l • crossoverBalancedCutColumns) K

theorem ginibreRingFrameNormalScale_sq (l : ℕ) :
    (ginibreRingFrameNormalScale l)^2=((1/(l+1):ℝ):ℂ) := by
  have hL : 0<((l+1:ℕ):ℝ) := by positivity
  unfold ginibreRingFrameNormalScale
  rw [← Complex.ofReal_pow,inv_pow,Real.sq_sqrt hL.le,Nat.cast_succ,one_div]

theorem det_one_add_crossoverIdealBalancedPhysical (K : A) (P₀ Q₀ : J→H) :
    (1+crossoverIdealBalancedPhysical K P₀ Q₀).det =
      (Matrix.fromBlocks (1+K) crossoverBalancedCutColumns
        (crossoverBalancedCutReadout P₀ Q₀ ((1/(l+1):ℝ):ℂ)) (0:Matrix N N ℂ)).det := by
  let c := ginibreRingFrameNormalScale l
  let D : Matrix (I⊕I) N ℂ := crossoverBalancedCutColumns
  let W : Matrix N (I⊕I) ℂ :=
    Matrix.fromBlocks (crossoverBlockCausalOuterRight P₀) 0 0 (crossoverBlockCausalOuterRight Q₀)
  let E := crossoverBalancedCutReadout P₀ Q₀ ((1/(l+1):ℝ):ℂ)
  have hc : c≠0 := ginibreRingFrameNormalScale_ne_zero l
  have hE : E=-(c^2 • W) := by
    unfold E
    rw [← ginibreRingFrameNormalScale_sq l]
    change (Matrix.fromBlocks
      (crossoverBlockCausalOuterRight (fun i ↦ (-(c^2)) • P₀ i)) 0 0
      (crossoverBlockCausalOuterRight (fun i ↦ (-(c^2)) • Q₀ i)))=_
    change Matrix.fromBlocks ((-(c^2)) • crossoverBlockCausalOuterRight P₀) 0 0
      ((-(c^2)) • crossoverBlockCausalOuterRight Q₀)=_
    simp only [W,Matrix.fromBlocks_smul,Matrix.fromBlocks_neg,neg_zero,smul_zero,neg_smul]
  have hS : (1+crossoverIdealBalancedPhysical K P₀ Q₀ : S)=
      Matrix.fromBlocks (0:Matrix N N ℂ) (c • W) (c • D) (1+K) := by
    rw [← Matrix.fromBlocks_one]
    simp only [crossoverIdealBalancedPhysical,crossoverBalancedPhysicalOutput,Matrix.fromBlocks_add,
      add_neg_cancel,zero_add,c,W,D]
  let T := Matrix.fromBlocks (1+K) (c • D) (c • W) (0:Matrix N N ℂ)
  let e : (N⊕(I⊕I))≃((I⊕I)⊕N) := Equiv.sumComm _ _
  have hT : T.submatrix e e=1+crossoverIdealBalancedPhysical K P₀ Q₀ := by
    rw [hS]
    ext (i|i) (j|j) <;> rfl
  rw [← hT,Matrix.det_submatrix_equiv_self]
  let Z : Matrix ((I⊕I)⊕N) ((I⊕I)⊕N) ℂ :=
    Matrix.fromBlocks (1:A) 0 0 (-(1:Matrix N N ℂ))
  have hZ : Z.det=1 := by
    simp only [Z,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul,Matrix.det_neg,mul_one]
    exact (show Even (Fintype.card N) by rw [Fintype.card_sum]; exact Even.add_self _).neg_one_pow
  have hFlip : Z*T=Matrix.fromBlocks (1+K) (c • D) (c⁻¹ • E) (0:Matrix N N ℂ) := by
    simp only [Z,T,Matrix.fromBlocks_multiply,Matrix.one_mul,Matrix.zero_mul,Matrix.mul_zero,
      Matrix.neg_mul,Matrix.mul_one,zero_add,add_zero,neg_zero]
    congr 1
    rw [hE,smul_neg,smul_smul,pow_two,← mul_assoc,inv_mul_cancel₀ hc,one_mul]
  rw [← one_mul T.det,← hZ,← Matrix.det_mul,hFlip,det_crossoverBorder_scales _ _ _ _ hc]

theorem trace_crossoverCalibratedPhysical (r s : ℂ) (P₀ : A) (hP : IsUnit P₀.det)
    (B : S) :
    (crossoverCalibratedBorder r s P₀ B).trace=-(Fintype.card N:ℂ)+B.toBlocks₂₂.trace := by
  simp only [crossoverCalibratedBorder,ginibreTrace_fromBlocks,Matrix.trace_neg,Matrix.trace_one]
  rw [Matrix.trace_mul_comm _ P₀,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hP,Matrix.one_mul]

theorem trace_crossoverIdealBalancedPhysical (K : A) (P₀ Q₀ : J→H) :
    (crossoverIdealBalancedPhysical K P₀ Q₀).trace=-(Fintype.card N:ℂ)+K.trace := by
  simp only [crossoverIdealBalancedPhysical,ginibreTrace_fromBlocks,Matrix.trace_neg,Matrix.trace_one]

end NHBandPoisson
