module

public import NHBandPoisson.MatrixTraceDecomposition
public import NHBandPoisson.GaussianTraceTranslatedPlanarLaw

/-! The standardized actual matrix trace and the original unfolded
spectrum are obtained by translating the independent centered spectrum. -/

@[expose] public noncomputable section

open Function MeasureTheory
open scoped NNReal

namespace NHBandPoisson

variable {W L : ℕ}

def standardizedMatrixTrace (A : BandMatrix W L) : ℂ :=
  matrixMeanTrace A*((Real.sqrt (traceShiftVariance W L:ℝ))⁻¹:ℝ)

theorem continuous_standardizedMatrixTrace (W L : ℕ) :
    Continuous (standardizedMatrixTrace (W := W) (L := L)) :=
  (continuous_matrixMeanTrace W L).mul continuous_const

theorem circularGaussian_map_standardize {σ : ℝ≥0} (hσ : 0 < σ) :
    (circularGaussian σ).map (fun t : ℂ ↦ t*(((Real.sqrt (σ:ℝ))⁻¹:ℝ):ℂ)) = circularGaussian 1 := by
  rw [circularGaussian_scaled_real_map]
  congr 1
  apply NNReal.coe_injective
  rw [NNReal.coe_mul,Real.coe_toNNReal _ (sq_nonneg _),inv_pow,Real.sq_sqrt σ.coe_nonneg,NNReal.coe_one]
  exact mul_inv_cancel₀ (by exact_mod_cast hσ.ne')

def traceSpectralPointProcessLaw (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ]
    (s : ℝ) (z : ℂ) : ProbabilityMeasure (ℂ × PlanarVagueMeasure) :=
  ⟨μ.map (fun A ↦ (standardizedMatrixTrace A,PlanarVagueMeasure.ofFinite
    (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)))),inferInstance⟩

set_option maxHeartbeats 4700000 in
theorem traceSpectralPointProcessLaw_addTraceShift_eq_gaussian (hW : 0 < W) (hL : 0 < L)
    (M : Measure (BandMatrix W L)) [IsProbabilityMeasure M]
    (hM : ∀ᵐ A ∂M, matrixMeanTrace A = 0) (s : ℝ) (z : ℂ) :
    traceSpectralPointProcessLaw (((circularGaussian (traceShiftVariance W L)).prod M).map addScalarMatrix) s z =
      gaussianTraceTranslatedPlanarLaw (s*Real.sqrt (traceShiftVariance W L:ℝ))
        (scaledBandSpectralPointProcessLaw M s z) := by
  let σ := traceShiftVariance W L
  let c := Real.sqrt (σ:ℝ)
  let γ := circularGaussian σ
  let U (t : ℂ) := t*((c⁻¹:ℝ):ℂ)
  let C (A : BandMatrix W L) := PlanarVagueMeasure.ofFinite
    (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z))
  let T (p : ℂ × PlanarVagueMeasure) :=
    (p.1,PlanarVagueMeasure.translate (-((↑(s*c):ℂ)*p.1)) p.2)
  let G (A : BandMatrix W L) := (standardizedMatrixTrace A,C A)
  have hσ : 0 < σ := traceShiftVariance_pos hW hL
  have hc : c ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hσ)).ne'
  have hC : Measurable C := PlanarVagueMeasure.continuous_ofFinite.measurable.comp
    (measurable_pi_iff.mpr fun j ↦
      (measurable_orderedEigenvalues.eval (a := j)).sub_const z |>.const_mul (s:ℂ))
  have hU : Measurable U := measurable_id.mul measurable_const
  have hG : Measurable G := (continuous_standardizedMatrixTrace W L).measurable.prodMk hC
  have hT : Measurable T := (continuous_fst.prodMk
    (PlanarVagueMeasure.continuous_translate_joint.comp
      (continuous_snd.prodMk ((continuous_const.mul continuous_fst).neg)))).measurable
  have hPair : Measurable (Prod.map U C) := (hU.comp measurable_fst).prodMk (hC.comp measurable_snd)
  have hLaw : γ.map U = circularGaussian 1 := circularGaussian_map_standardize hσ
  have hShift := (continuous_addScalarMatrix W L).measurable
  apply ProbabilityMeasure.toMeasure_injective
  change ((γ.prod M).map addScalarMatrix).map G = ((circularGaussian 1).prod (M.map C)).map T
  rw [← hLaw,Measure.map_map hG hShift,Measure.map_prod_map γ M hU hC,Measure.map_map hT hPair]
  apply Measure.map_congr
  have hS : MeasurePreserving (Prod.snd : ℂ × BandMatrix W L → BandMatrix W L) (γ.prod M) M :=
    measurePreserving_snd
  filter_upwards [hS.quasiMeasurePreserving.ae hM] with p hp
  have hTrace : matrixMeanTrace (addScalarMatrix p) = p.1 := by
    rw [addScalarMatrix,matrixMeanTrace_add_smul_one hW hL,hp,zero_add]
  have hScale : (↑(s*c):ℂ)*U p.1 = (s:ℂ)*p.1 := by
    simp only [U,Complex.ofReal_mul,Complex.ofReal_inv]
    field_simp [show (c:ℂ) ≠ 0 by exact_mod_cast hc]
  have hEq : PlanarVagueMeasure.translate ((s:ℂ)*p.1) (C (addScalarMatrix p)) = C p.2 :=
    translate_scaledSpectralConfiguration_addScalar s z p.1 p.2
  change (standardizedMatrixTrace (addScalarMatrix p), C (addScalarMatrix p)) =
    (U p.1, PlanarVagueMeasure.translate (-((↑(s*c):ℂ)*U p.1)) (C p.2))
  rw [hScale,← hEq,PlanarVagueMeasure.translate_translate,neg_add_cancel,PlanarVagueMeasure.translate_zero,
    standardizedMatrixTrace,hTrace]

end NHBandPoisson

