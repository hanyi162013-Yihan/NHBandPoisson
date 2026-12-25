module

public import NHBandPoisson.CrossoverArcSpatialBorderDuality
public import NHBandPoisson.CrossoverArcSpatialMeanBlocks
public import NHBandPoisson.CrossoverRankOneSchurConstraint

/-! The exact noncentral Schur regression mean has one scalar source
per physical block in the ambient projection formula. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ComplexOrder

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "J" => Fin (l+1)
local notation "U" => ComplexUnitary R
variable (d : (Fin 1⊕Fin m)≃Site (1+k) (l+1))
variable (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
local notation "S" => schurFlagReindexedRingSupport d

set_option maxHeartbeats 2500000 in
theorem crossoverRankOneRegressedMatrix_one_zero_eq_ringMean
    (u : U) (hu : ∀ i,(schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q)
      (schurFlagUnitaryColumns u) i).det≠0) :
    crossoverRankOneRegressedMatrix d q 1 u 0=
      schurFlagBlockRegressionMean (fun i ↦ (d i).1) (schurFlagRingNormalizedProjection d)
        (schurFlagUnitaryColumns u) 1 := by
  let b (i : R) := (d i).1
  let Q := schurFlagUnitaryColumns u
  let P := schurFlagRingActiveProjection d
  have hP (i : R) : schurFlagRowSupportProjection S i=P (b i) := by
    change schurFlagRowSupportProjection S i=schurFlagRingActiveProjection d (b i)
    rw [schurFlagRingActiveProjection_diagonal]
    rfl
  have hA : schurFlagUpperOfSpectral (fun _ : Fin 1 ↦ (1:ℂ)) 0=1 := by
    ext i j
    have hi : i=0 := Subsingleton.elim _ _
    have hj : j=0 := Subsingleton.elim _ _
    subst i j
    simp
  have hZ : schurFlagSplitAmbientNoise S q (schurFlagBandGaussianArray b 0
      (0:J × (R × R)→ℂ))=0 := by
    funext i j
    simp [schurFlagSplitAmbientNoise,schurFlagBandGaussianArray]
  have hR := schurFlagSplitRowsMatrix_intrinsicRegression_block S q b P hP Q
    (1:Matrix (Fin 1) (Fin 1) ℂ) 0 (0:J × (R × R)→ℂ)
  rw [hZ] at hR
  have hZero : Matrix.of (fun _ _ : R ↦ (0:ℂ))=0 := rfl
  simp only [Complex.ofReal_zero,zero_mul,hZero,Matrix.mul_zero,
    Finset.sum_const_zero,add_zero] at hR
  unfold crossoverRankOneRegressedMatrix
  rw [hA,hR]
  unfold schurFlagBlockRegressionMean
  apply Finset.sum_congr rfl
  intro i _
  have hG : (flagConstraintCovariance (P i) Q).PosDef :=
    schurFlagRingRawBlockCovariance_posDef d q (by omega : 0<1+k) Q hu i
  have hh := flagConstraintCovariance_inv_oneThird (P i) Q hG
  change schurFlagBlockProjection b i*(Q*1)*((flagConstraintCovariance (P i) Q)⁻¹*Qᴴ*P i)=
    schurFlagBlockProjection b i*(Q*1)*
      ((flagConstraintCovariance ((1/3:ℂ) • P i) Q)⁻¹*Qᴴ*((1/3:ℂ) • P i))
  rw [hh]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  norm_num

theorem crossoverRankOneSpatialMean_eq_siteProjection
    (a : J→ℂ) (u : U)
    (hu : ∀ i,(schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q)
      (schurFlagUnitaryColumns u) i).det≠0) :
    let Q := schurFlagUnitaryColumns u
    let P := schurFlagRingNormalizedProjection d
    let E (i : J) := schurFlagBlockProjection (fun r ↦ (d r).1) i
    Matrix.diagonal (fun r : R ↦ a (d r).1)*crossoverRankOneRegressedMatrix d q 1 u 0=
      ∑ i : J,E i*(Q*crossoverRankOneScalarMatrix (a i))*
        ((flagConstraintCovariance (P i) Q)⁻¹*Qᴴ*P i) := by
  intro Q P E
  rw [crossoverRankOneRegressedMatrix_one_zero_eq_ringMean d q u hu]
  unfold schurFlagBlockRegressionMean
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hE : Matrix.diagonal (fun r : R ↦ a (d r).1)*E i=a i • E i := by
    unfold E schurFlagBlockProjection
    rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_smul]
    congr 1
    funext r
    by_cases hr : (d r).1=i <;> simp [hr]
  let D := Matrix.diagonal (fun r : R ↦ a (d r).1)
  let C := (flagConstraintCovariance (P i) Q)⁻¹*Qᴴ*P i
  change D*(E i*(Q*(1:Matrix (Fin 1) (Fin 1) ℂ))*C)=
    E i*(Q*crossoverRankOneScalarMatrix (a i))*C
  have hMul : D*(E i*Q*C)=(D*E i)*Q*C := by simp only [Matrix.mul_assoc]
  rw [Matrix.mul_one,hMul,hE]
  simp only [crossoverRankOneScalarMatrix,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]

theorem crossoverRankOneSpatialDualMean_eq_projected
    (a z : J→ℂ) (u v : U)
    (hu : ∀ i,(schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q)
      (schurFlagUnitaryColumns u) i).det≠0) :
    let X := Matrix.diagonal (fun r : R ↦ a (d r).1)*crossoverRankOneRegressedMatrix d q 1 u 0-
      Matrix.diagonal (fun r : R ↦ z (d r).1)
    (schurFlagComplementColumns v)ᴴ*X*schurFlagComplementColumns u=
      ginibreSpatialProjectedFlagMean (fun i ↦ schurFlagBlockProjection (fun r ↦ (d r).1) i)
        (schurFlagRingNormalizedProjection d) (schurFlagUnitaryColumns u)
        (schurFlagComplementColumns v) (schurFlagComplementColumns u)
        (fun i ↦ crossoverRankOneScalarMatrix (a i)) (Matrix.diagonal (fun r : R ↦ z (d r).1)) := by
  intro X
  unfold X ginibreSpatialProjectedFlagMean
  rw [crossoverRankOneSpatialMean_eq_siteProjection d q a u hu]

end NHBandPoisson
