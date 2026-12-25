module

public import NHBandPoisson.GinibreFrameConditionedRowKernel
public import NHBandPoisson.GinibreCyclicRowTangentUnits
public import NHBandPoisson.GinibreScalarTangentFreeLaw
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.Probability.Kernel.Composition.MapComap

/-! A rank step in tangent units has the additive diagonal bridge, a
conditioned Gaussian row, and the weighted closing-density ratio. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal ComplexOrder Kronecker

namespace NHBandPoisson

variable {n k : ℕ}
local notation "I" => Fin k
local notation "J" => Fin (n+1)
local notation "X" => HermitianMatrixCoordinates k
local notation "M" => Matrix I I ℂ
local notation "V" => Fin n → I → ℂ
local notation "A" => Fin n → ℝ

theorem ginibreFrameCyclicConstraintDensity_scale_eq {q δ W : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hBulk : q≤1-δ) (hW : 0<W)
    (a : A) (x : Fin n → X) :
    let K := ginibreCyclicComplexRowCovariance n q W
    let Q := gaussianConstraintCovariance (ginibreFrameReindexedRowCovariance K)
      (ginibreFrameClosingGaussianConstraint a x)
    let E := ginibreFrameClosingRowWeight a x
    gaussianProperComplexDensity Q 0/gaussianProperComplexDensity (K ⊗ₖ (1:M)) 0 =
      ginibreCyclicAdditiveRowScale k n q W*ginibreRowConstraintDensityRatio K E := by
  intro K Q E
  let Q₀ := gaussianConstraintCovariance (K ⊗ₖ (1:M)) (ginibreRowConstraintMatrix (fun _ : J ↦ (1:M)))
  have hK : K.PosDef := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
  have hE : IsUnit (∑ i, E i) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_det_sum_ginibreFrameClosingRowWeight a x)
  have hRatio := gaussianProperComplexDensity_constraint_ratio K hK E hE
  dsimp only at hRatio
  have hQ : Q=gaussianConstraintCovariance (K ⊗ₖ (1:M)) (ginibreRowConstraintMatrix E) :=
    gaussianConstraintCovariance_ginibreFrameReindexedRowCovariance K a x
  rw [← hQ] at hRatio
  have hQ₀ : Q₀.PosDef := by
    apply posDef_ginibreRowConstraintCovariance (hK.kronecker Matrix.PosDef.one)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [← Nat.cast_smul_eq_nsmul ℂ,Matrix.det_smul,Matrix.det_one,mul_one]
    exact (isUnit_iff_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero n)).pow _
  have h₀ : gaussianProperComplexDensity Q₀ 0≠0 := (gaussianProperComplexDensity_pos hQ₀ 0).ne'
  rw [← hRatio]
  change _ = (gaussianProperComplexDensity Q₀ 0/gaussianProperComplexDensity (K ⊗ₖ (1:M)) 0) *
    (gaussianProperComplexDensity Q 0/gaussianProperComplexDensity Q₀ 0)
  field_simp

theorem ginibreRowConstraintDensityRatio_nonneg_frozen (K : Matrix J J ℂ) (hK : K.PosDef)
    (a : A) (x : Fin n → X) :
    0≤ginibreRowConstraintDensityRatio K (ginibreFrameClosingRowWeight a x) := by
  let E := ginibreFrameClosingRowWeight a x
  unfold ginibreRowConstraintDensityRatio
  have hE : IsUnit (∑ i, E i) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_det_sum_ginibreFrameClosingRowWeight a x)
  have hC := posDef_ginibreRowConstraintCovariance
    (hK.kronecker (Matrix.PosDef.one : (1:M).PosDef)) E hE
  have h := hK.posSemidef.dotProduct_mulVec_nonneg (fun _ : J ↦ (1:ℂ))
  have hS : 0≤(∑ i, ∑ j, K i j).re := (Complex.nonneg_iff.mp
    (by simpa only [Matrix.mulVec,dotProduct,Pi.star_apply,star_one,mul_one,one_mul] using h)).1
  exact div_nonneg (pow_nonneg hS _) (Complex.nonneg_iff.mp hC.det_pos.le).1

theorem lintegral_ginibreFrameQuadraticHaarWeight_rank_step_kernel
    {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W)
    (a : A) (x : Fin n → X) {f : V → ℝ≥0∞} (hf : Measurable f) :
    let K := ginibreCyclicComplexRowCovariance n q W
    let hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
    let E := ginibreFrameClosingRowWeight a x
    (∫⁻ w, ginibreFrameQuadraticHaarWeight q W (ginibreFrameRankAssemble x a w)*f w)=
      ginibreFrameQuadraticHaarWeight q W x * ginibreScalarTangentFreeWeight q W a *
        ENNReal.ofReal (ginibreCyclicAdditiveRowScale k n q W) *
        ENNReal.ofReal (ginibreRowConstraintDensityRatio K E) *
        ∫⁻ w, f w ∂ginibreFrameConditionedRowKernel K hK (a,x) := by
  intro K hK E
  have h := lintegral_ginibreFrameQuadraticHaarWeight_rank_step hq hδ hδ' hBulk hW a x hf
  dsimp only at h
  have hQ := ginibreFrameCyclicConstraintDensity_scale_eq hq hδ hBulk hW a x
  dsimp only at hQ
  rw [h,hQ,← ginibreScalarTangentFreeWeight_eq_diagonal,
    ENNReal.ofReal_mul (by rw [ginibreCyclicAdditiveRowScale_eq_tangentUnits hq hδ hδ' hBulk hW]; positivity),
    ginibreFrameConditionedRowKernel_apply,lintegral_map hf
      (ginibreComplexRowRealificationEquiv n k).symm.measurable]
  simp only [mul_assoc]
  rfl

end NHBandPoisson
