module

public import NHBandPoisson.GinibreSimplexSchurIntegral
public import NHBandPoisson.GinibrePositiveFrameCone

/-! The equal-source part of the Schur cost places the positive frame
under the marked cone law at the bulk energy. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "T" => (FlagLowerEntry k→ℂ)
local notation "X" => HermitianMatrixCoordinates k

theorem ginibreFrameMarkedAction_eq_massCost (B : J→M) (q : ℝ) :
    frameMassMarkedAction B (frameMassThreePointAverage (finRotate (l+1)) B) q=
      frameMassAction B (frameMassThreePointAverage (finRotate (l+1)) B)+
        q*(ginibreSchurMassCost B (1:M)-(k:ℝ)*(l+1:ℝ)) := by
  unfold frameMassMarkedAction ginibreSchurMassCost
  simp only [conjTranspose_one,Matrix.one_mul,Matrix.mul_one,Fintype.card_fin,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_comm]

theorem schurFlagConeActionWeight_mul_exp_schurCost_eq_marked
    (W : ℕ) (q : ℝ) (B : J→M) (A : M) :
    (schurFlagConeActionWeight W B).toReal*Real.exp (-(W:ℝ)*ginibreSchurMassCost B A)=
      Real.exp (-(W:ℝ)*q*(k:ℝ)*(l+1:ℝ))*(ginibrePositiveFrameConeWeight W q B).toReal*
        Real.exp (-(W:ℝ)*(ginibreSchurMassCost B A-q*ginibreSchurMassCost B (1:M))) := by
  unfold schurFlagConeActionWeight ginibrePositiveFrameConeWeight
  rw [ginibreFrameMarkedAction_eq_massCost]
  simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _),← Real.exp_add]
  congr 1
  ring

def ginibreSchurSimplexMarkedDensity (W : ℕ) (q : ℝ) (y : Fin l→X) : ℝ≥0∞ :=
  ginibreConeTupleDensity (ginibrePositiveFrameConeWeight W q)
    (ginibreConeSumSlice (hermitianMatrixReadout (1:M)) y)

def ginibreSchurMassShiftedTriangularIntegral (W : ℕ) (q : ℝ) (z : F→ℂ)
    (w : (J→M)×T→ℂ) (B : J→M) : ℂ :=
  ∫ v : T,Real.exp (-(W:ℝ)*(ginibreSchurMassCost B (schurFlagUpperOfSpectral z v)-
    q*ginibreSchurMassCost B (1:M))) • w (B,v)

theorem measurable_ginibreSchurMassShiftedTriangularIntegral
    (W : ℕ) (q : ℝ) (z : F→ℂ) (w : (J→M)×T→ℂ) (hw : Measurable w) :
    Measurable (ginibreSchurMassShiftedTriangularIntegral W q z w) := by
  have hUpper : Measurable (schurFlagUpperOfSpectral z) :=
    continuous_schurFlagUpperOfSpectral.measurable.comp (measurable_const.prodMk measurable_id)
  have hCost := measurable_ginibreSchurMassCost (l:=l) (k:=k)
  have hShifted := (hCost.comp (measurable_fst.prodMk (hUpper.comp measurable_snd))).sub
    ((hCost.comp (measurable_fst.prodMk (measurable_const (a:=(1:M))))).const_mul q)
  have hG := (Real.measurable_exp.comp (hShifted.const_mul (-(W:ℝ)))).smul hw
  exact hG.stronglyMeasurable.integral_prod_right'.measurable

theorem integral_ginibreSchurSimplex_recenter (W : ℕ) (q : ℝ) (z : F→ℂ)
    (w : (J→M)×T→ℂ) :
    (∫ y : Fin l→X,(ginibreSchurSimplexDensity W y).toReal •
      ginibreSchurMassTriangularIntegral W z w (ginibreSchurSimplexField y))=
      Real.exp (-(W:ℝ)*q*(k:ℝ)*(l+1:ℝ)) •
        ∫ y : Fin l→X,(ginibreSchurSimplexMarkedDensity W q y).toReal •
          ginibreSchurMassShiftedTriangularIntegral W q z w (ginibreSchurSimplexField y) := by
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with y
  unfold ginibreSchurMassTriangularIntegral ginibreSchurMassShiftedTriangularIntegral
  simp only [← integral_smul,smul_smul]
  apply integral_congr_ae
  filter_upwards with v
  unfold ginibreSchurSimplexDensity ginibreSchurSimplexMarkedDensity ginibreConeTupleDensity
  let B := ginibreSchurSimplexField y
  let h := (∏ i,hermitianConeWeight (ginibreConeSumSlice (hermitianMatrixReadout (1:M)) y i)).toReal
  simp only [ENNReal.toReal_mul]
  change (h*(schurFlagConeActionWeight W B).toReal*Real.exp (-(W:ℝ)*
      ginibreSchurMassCost B (schurFlagUpperOfSpectral z v))) • w (B,v)=
    (Real.exp (-(W:ℝ)*q*(k:ℝ)*(l+1:ℝ))*((h*(ginibrePositiveFrameConeWeight W q B).toReal)*
      Real.exp (-(W:ℝ)*(ginibreSchurMassCost B (schurFlagUpperOfSpectral z v)-
        q*ginibreSchurMassCost B (1:M))))) • w (B,v)
  rw [mul_assoc h,schurFlagConeActionWeight_mul_exp_schurCost_eq_marked]
  congr 1
  ring

end NHBandPoisson
