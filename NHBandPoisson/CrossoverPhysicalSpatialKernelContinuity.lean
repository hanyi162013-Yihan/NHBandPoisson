module

public import NHBandPoisson.CrossoverPhysicalSpatialWeightedComparison
public import NHBandPoisson.ComplexUnitaryHaar

/-! On fixed physical frames the finite spatial determinant weights are
continuous in the strict, radial, and angular coordinates. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "Q" => Matrix (J × F) F ℂ
local notation "V" => Matrix (J × F) (Fin ((k+1)*l)) ℂ

theorem continuous_ginibreRingOrdinaryRedistributedFactor (z : F → ℂ) (i : J) :
    Continuous (fun p : (J → M) × (J → U) ↦ ginibreRingOrdinaryRedistributedFactor z p.1 p.2 i) := by
  have hVal : Continuous (fun u : U ↦ u.val) := continuous_subtype_val
  have hY (v : J) (a b : F) :
      Continuous (fun p : (J → M) × (J → U) ↦ (p.2 v).val a b) := by
    have h : Continuous (fun p : (J → M) × (J → U) ↦ p.2 v) :=
      (continuous_apply v).comp continuous_snd
    exact (continuous_apply b).comp ((continuous_apply a).comp (hVal.comp h))
  unfold ginibreRingOrdinaryRedistributedFactor
  apply Continuous.matrix_det
  apply continuous_matrix
  intro a b
  rcases a with a | a <;> rcases b with b | b
  all_goals simp only [ginibreFormalOrdinaryMatrix,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.map_apply,Matrix.of_apply,
    Matrix.neg_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,RingHom.id_apply]
  · exact continuous_const
  · apply Continuous.neg
    exact continuous_finsetSum _ fun j _ ↦ (by fun_prop : Continuous (fun p : (J → M) × (J → U) ↦ p.1 i a j)).mul (hY i j b)
  · exact continuous_finsetSum _ fun j _ ↦ (hY j b a).star.const_mul _
  · exact continuous_const

theorem continuous_ginibreRingSpatialSpecialRadialFactor
    (z : F → ℂ) (a : J → ℂ) (ε : ℝ) (A : Q) (B : V) :
    Continuous (fun p : (J → M) × ((J → M) × (J → U)) ↦
      ginibreRingSpatialSpecialRadialFactor z p.1 a ε A B p.2.1 p.2.2) := by
  let S (p : (J → M) × ((J → M) × (J → U))) := ginibreSpatialProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive A B B p.1
    (Matrix.diagonal (fun i : J × F ↦ -(ε:ℂ)*a i.1))
  have hVal : Continuous (fun u : U ↦ u.val) := continuous_subtype_val
  have hY (v : J) (a b : F) :
      Continuous (fun p : (J → M) × ((J → M) × (J → U)) ↦ (p.2.2 v).val a b) := by
    have h : Continuous (fun p : (J → M) × ((J → M) × (J → U)) ↦ p.2.2 v) :=
      (continuous_apply v).comp (continuous_snd.comp continuous_snd)
    exact (continuous_apply b).comp ((continuous_apply a).comp (hVal.comp h))
  have hS : Continuous S := by
    unfold S ginibreSpatialProjectedFlagMean
    fun_prop
  unfold ginibreRingSpatialSpecialRadialFactor
  apply Continuous.matrix_det
  change Continuous (fun p : (J → M) × ((J → M) × (J → U)) ↦ ginibreFormalSpecialMatrix (RingHom.id ℂ) (S p) z
    (fun i ↦ Bᴴ*ginibreRingAmplitudeBlock i*B)
    (fun i ↦ flagComplementCovariance (ginibreRingAmplitudeActive i) A B)
    (fun i ↦ p.2.1 i*(p.2.2 i).val) (fun i ↦ (p.2.2 i).valᴴ))
  apply continuous_matrix
  intro i j
  rcases i with i | i <;> rcases j with j | j
  all_goals simp only [ginibreFormalSpecialMatrix,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.map_apply,Matrix.of_apply,
    Matrix.conjTranspose_apply,Matrix.blockDiagonal_apply,Matrix.mul_apply,Matrix.sub_apply,RingHom.id_apply]
  · split_ifs <;> fun_prop
  · apply Continuous.neg
    apply continuous_finsetSum
    intro v _
    apply Continuous.const_mul
    exact continuous_finsetSum _ fun a _ ↦
      (by fun_prop : Continuous (fun p : (J → M) × ((J → M) × (J → U)) ↦ p.2.1 v i.2 a)).mul
        (hY v a j.2)
  · exact continuous_finsetSum _ fun v _ ↦ (hY v j.2 i.2).star.const_mul _
  · split_ifs <;> fun_prop

theorem continuous_ginibreSpatialMeanCost_fixedFrame (A : Q) :
    Continuous (ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive A) := by
  unfold ginibreSpatialMeanCost
  fun_prop

end NHBandPoisson
