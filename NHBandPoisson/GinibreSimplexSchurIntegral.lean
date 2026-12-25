module

public import NHBandPoisson.GinibreSimplexSignedFrameIntegral
public import NHBandPoisson.GinibrePhysicalGradeZeroMeasurable
public import NHBandPoisson.SchurFlagRingFrameAction
public import NHBandPoisson.SchurFlagHaarBlockRank

/-! The exact row-constrained Schur integral against signed tests of the
block Gram field and triangular entries in simplex coordinates. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped NNReal ENNReal BigOperators ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l p m : ℕ}
local notation "J" => Fin (l+1)
local notation "R" => Fin k⊕Fin m
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "T" => (FlagLowerEntry k→ℂ)
local notation "X" => HermitianMatrixCoordinates k

def ginibreSchurMassCost (B : J→M) (A : M) : ℝ :=
  ∑ i, (Aᴴ*B i*A*(frameMassThreePointAverage (finRotate (l+1)) B i)⁻¹).trace.re

theorem ginibreSchurMassCost_eq_ringSchurCost (hL : 3≤l+1)
    (d : R≃Site (k+p) (l+1)) (V : Matrix R (Fin k) ℂ) (A : M) :
    ginibreSchurMassCost (schurFlagRingBlockMass d V) A=schurFlagRingSchurCost d V A := by
  simp only [ginibreSchurMassCost,schurFlagRingSchurCost,
    schurFlagRingBlockCovariance_eq_threePointAverage hL]

theorem measurable_ginibreSchurMassCost :
    Measurable (fun x : (J→M)×M ↦ ginibreSchurMassCost x.1 x.2) := by
  let e := finRotate (l+1)
  have hB (i : J) : Measurable (fun x : (J→M)×M ↦ x.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hS (i : J) : Measurable (fun x : (J→M)×M ↦ frameMassThreePointAverage e x.1 i) :=
    (((hB (e.symm i)).add (hB i)).add (hB (e i))).const_smul (1/3:ℂ)
  have hInv : Measurable (fun A : M ↦ A⁻¹) :=
    ginibreMeasurable_matrix_inv_of_continuous continuous_id
  have hStar : Measurable (fun A : M ↦ Aᴴ) := continuous_id.matrix_conjTranspose.measurable
  unfold ginibreSchurMassCost
  apply Finset.measurable_fun_sum
  intro i _
  exact (Complex.continuous_re.measurable.comp continuous_id.matrix_trace.measurable).comp
    (ginibreMeasurable_matrix_mul
      (ginibreMeasurable_matrix_mul
        (ginibreMeasurable_matrix_mul (hStar.comp measurable_snd) (hB i)) measurable_snd)
      (hInv.comp (hS i)))

def ginibreSchurMassTriangularIntegral (W : ℕ) (z : Fin k→ℂ) (w : (J→M)×T→ℂ)
    (B : J→M) : ℂ :=
  ∫ v : T, Real.exp (-(W:ℝ)*ginibreSchurMassCost B (schurFlagUpperOfSpectral z v)) • w (B,v)

theorem measurable_ginibreSchurMassTriangularIntegral
    (W : ℕ) (z : Fin k→ℂ) (w : (J→M)×T→ℂ) (hw : Measurable w) :
    Measurable (ginibreSchurMassTriangularIntegral W z w) := by
  have hUpper : Measurable (schurFlagUpperOfSpectral z) :=
    continuous_schurFlagUpperOfSpectral.measurable.comp (measurable_const.prodMk measurable_id)
  have hCost := (measurable_ginibreSchurMassCost (l:=l) (k:=k)).comp
    (measurable_fst.prodMk (hUpper.comp measurable_snd))
  have hIntegrand := (Real.measurable_exp.comp (hCost.const_mul (-(W:ℝ)))).smul hw
  exact hIntegrand.stronglyMeasurable.integral_prod_right'.measurable

set_option maxHeartbeats 3000000 in
theorem integral_schurFlagHaarRowDensity_eq_simplex_for_complex_gram_test
    (d : R≃Site (k+p) (l+1))
    (pv : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
    (hW : 0<k+p) (hL : 3≤l+1) (z : Fin k→ℂ)
    (w : (J→M)×T→ℂ) (hw : Measurable w) :
    let W := k+p
    let N := W*(l+1)
    let C := (complexWishartDensityConstant k p)^(l+1)*
      (complexWishartDensityConstant k (N-k))⁻¹
    let B (u : ComplexUnitary R) := schurFlagRingBlockMass d (schurFlagUnitaryColumns u)
    (∫ u,(∫ v : T,(schurFlagRowConstraintDensity (schurFlagReindexedRingSupport d) pv
        ((6*(W:ℝ≥0))⁻¹) (schurFlagUnitaryColumns u) (schurFlagUpperOfSpectral z v)).toReal •
          w (B u,v)) ∂complexUnitaryHaar R) =
      (((W:ℝ)/Real.pi)^(k*N)*C.toReal) •
        ∫ y : Fin l→X,(ginibreSchurSimplexDensity W y).toReal •
          ginibreSchurMassTriangularIntegral W z w (ginibreSchurSimplexField y) := by
  intro W N C B
  let K := ((W:ℝ)/Real.pi)^(k*N)
  let g := ginibreSchurMassTriangularIntegral W z w
  have hRow : ∀ᵐ u ∂complexUnitaryHaar R, ∀ v : T,
      (schurFlagRowConstraintDensity (schurFlagReindexedRingSupport d) pv
        ((6*(W:ℝ≥0))⁻¹) (schurFlagUnitaryColumns u) (schurFlagUpperOfSpectral z v)).toReal =
      (K*(schurFlagHaarCovarianceReciprocal d u).toReal)*
        Real.exp (-(W:ℝ)*ginibreSchurMassCost (B u) (schurFlagUpperOfSpectral z v)) := by
    filter_upwards [ae_haarFlag_rowPivots_ne_zero (schurFlagSupportedPivotEmbedding _ pv),
      ae_schurFlagRingBlockMass_posDef d hW (Nat.le_add_right k p)] with u hPivot hMass
    have hCov (i : J) : (schurFlagRingBlockCovariance d (schurFlagUnitaryColumns u) i).PosDef := by
      rw [schurFlagRingBlockCovariance_eq_threePointAverage hL]
      exact frameMassThreePointAverage_posDef _ _ hMass i
    have hProd : 0≤∏ i : J,(schurFlagRingBlockCovariance d (schurFlagUnitaryColumns u) i).det.re^W :=
      Finset.prod_nonneg (fun i _ ↦ pow_nonneg ((Complex.nonneg_iff.mp
        (hCov i).posSemidef.det_nonneg).1) _)
    intro v
    rw [schurFlagRowConstraintDensity_eq_ringBlockTrace d pv hW _ _ hPivot,
      ginibreSchurMassCost_eq_ringSchurCost hL d]
    unfold schurFlagHaarCovarianceReciprocal K
    rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (by positivity) (Real.exp_nonneg _)) hProd),
      ENNReal.toReal_ofReal (inv_nonneg.mpr hProd),div_eq_mul_inv]
    have hN : (l+1)*W=N := Nat.mul_comm _ _
    rw [hN,mul_right_comm]
  calc
    _ = ∫ u,K • ((schurFlagHaarCovarianceReciprocal d u).toReal • g (B u))
        ∂complexUnitaryHaar R := by
      apply integral_congr_ae
      filter_upwards [hRow] with u hu
      simp_rw [hu,mul_smul]
      rw [integral_smul,integral_smul]
      rfl
    _ = _ := by
      rw [integral_smul,integral_schurFlagHaarCovarianceReciprocal_eq_simplex_for_complex_gram_test
        p d hL g (measurable_ginibreSchurMassTriangularIntegral W z w hw)]
      simp only [smul_smul]
      rfl

end NHBandPoisson
