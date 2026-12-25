module

public import NHBandPoisson.CrossoverSourcePositivePhysicalTaylor
public import NHBandPoisson.CrossoverSourcePositiveTangentRingAverage

/-! The exact positive cross quadratic in the anchored Gram array is
controlled by its centered tangent limit and the closed-array cubic sum. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "I" => Fin (l+1)
local notation "U" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))

set_option maxHeartbeats 7200000 in
theorem norm_crossoverSourcePositive_anchoredCross_sub_le (q W : ℝ) (hW : 0 < W) (u : U)
    {B : ℝ} (hB : 0 ≤ B)
    (hH : ∀ i, ‖ginibreFrameAnchoredPrefix u i‖ ≤ B)
    (hHi : ∀ i, ‖(ginibreFrameAnchoredPrefix u i)⁻¹‖ ≤ B)
    (hSmall : ∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField u i) ≤ 1/160) :
    let e := finRotate (l+1)
    let s (i : I) := ginibreFrameCoordinateSize (ginibreFrameClosedTangentField u i)
    let F := ginibreFrameSiteMass (ginibreFrameAnchoredPrefix u)
    let a := (l+1 : ℝ)/W
    let c := crossoverSourcePositiveRingScalar (k+1) l q
    ‖crossoverRingFrameCrossQuadratic e F - ((a:ℂ) * c) • (1:M)‖ ≤
      a * ‖crossoverSourcePositiveTangentRingCentered q W u‖ +
        1300*B^2*∑ i, (s i+s (e i)+s (e.symm i))^3 := by
  intro e s F a c
  let H (i : I) := ginibreFrameActualTangentPrefix u i
  let f := ginibreFrameClosedTangentField u
  let g := frameMassIncrement e H
  let X (i : I) := hermitianMatrixOfCoordinates (f i)
  let P (i : I) := X i * (X i+X (e i)+X (e.symm i))
  let Q (i : I) := crossoverSourcePositiveLocalGramProduct (g i) (g (e i)) (g (e.symm i))
  let Z := ∑ i, (H i : M) * P i * (H i : M)⁻¹
  have hg (i : I) : g i = ginibreFrameTriangularUnit (f i) := by
    apply Units.ext
    unfold g frameMassIncrement
    rw [Units.val_mul,Matrix.coe_units_inv,ginibreFrameTriangularUnit_val]
    exact (ginibreFramePhysicalPrefix_relative u i (e i)).symm.trans
      (ginibreFramePhysicalPrefix_relative_fields u i).2
  have hQ : crossoverRingFrameCrossQuadratic e F = ∑ i, (H i : M) * Q i * (H i : M)⁻¹ :=
    crossoverRingFrameCrossQuadratic_eq_localGramProduct e H
  have hDiff : ‖crossoverRingFrameCrossQuadratic e F-Z‖ ≤ 1300*B^2*∑ i, (s i+s (e i)+s (e.symm i))^3 := by
    rw [hQ,show Z = ∑ i, (H i : M) * P i * (H i : M)⁻¹ from rfl,← Finset.sum_sub_distrib]
    simp only [← Matrix.sub_mul,← Matrix.mul_sub,Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hq : ‖Q i-P i‖ ≤ 1300*(s i+s (e i)+s (e.symm i))^3 := by
      unfold Q
      rw [hg,hg,hg]
      exact norm_crossoverSourcePositiveLocalGramProduct_sub_le (f i) (f (e i)) (f (e.symm i))
        (hSmall i) (hSmall (e i)) (hSmall (e.symm i))
    calc
      _ ≤ (‖(H i : M)‖*‖Q i-P i‖)*‖(H i : M)⁻¹‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (B*(1300*(s i+s (e i)+s (e.symm i))^3))*B := by
        have hr : 0 ≤ s i+s (e i)+s (e.symm i) :=
          add_nonneg (add_nonneg (ginibreFrameCoordinateSize_nonneg _) (ginibreFrameCoordinateSize_nonneg _))
            (ginibreFrameCoordinateSize_nonneg _)
        exact mul_le_mul (mul_le_mul (hH i) hq (norm_nonneg _) hB) (hHi i) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  let Y := crossoverSourcePositiveStandardized W (ginibreFrameQuadraticReadout u)
  have hY (i : I) : Y i = Real.sqrt W • X i := by
    exact (hermitianMatrixOfCoordinatesLinear (k+1)).map_smul _ _
  have hProd (i : I) : Y i*(Y i+Y (e i)+Y (e.symm i)) = W • P i := by
    simp only [hY,← smul_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Real.mul_self_sqrt hW.le,P]
  have hNorm : 0 ≤ a := by unfold a; positivity
  let L := (l+1 : ℝ)
  have hL : 0 < L := by unfold L; positivity
  have hScalar : ((a:ℂ)*c) • (1:M) = a • (c • (1:M)) := by
    ext i j
    simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul,mul_assoc]
  have hSplit : a • crossoverSourcePositiveTangentRingCentered q W u = Z - ((a:ℂ)*c) • (1:M) := by
    unfold crossoverSourcePositiveTangentRingCentered
    change a • (∑ i, (H i : M) * (L⁻¹ • (Y i*(Y i+Y (e i)+Y (e.symm i))-c • (1:M))) * (H i : M)⁻¹) = _
    rw [Finset.smul_sum]
    simp only [hProd,Matrix.mul_smul,Matrix.smul_mul,smul_smul,show a*L⁻¹ = W⁻¹ by unfold a L; field_simp,
      smul_sub,smul_smul,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]
    have hInv (i : I) : (H i : M) * (H i : M)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (H i).isUnit)
    simp_rw [hInv]
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul,hScalar]
    rw [show ((l+1 : ℕ) : ℝ)*W⁻¹ = a by unfold a; rw [div_eq_mul_inv,Nat.cast_add,Nat.cast_one]]
    simp only [show a*(L⁻¹*W) = 1 by unfold a L; field_simp,one_smul,Z]
  have hSum := norm_add_le (crossoverRingFrameCrossQuadratic e F-Z) (Z - ((a:ℂ)*c) • (1:M))
  rw [sub_add_sub_cancel,← hSplit,norm_smul,Real.norm_of_nonneg hNorm] at hSum
  exact hSum.trans ((add_le_add hDiff le_rfl).trans_eq (by ring))

end NHBandPoisson
