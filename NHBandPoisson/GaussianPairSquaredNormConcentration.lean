module

public import NHBandPoisson.GaussianQuadraticIntervalBound
public import NHBandPoisson.PoissonRadialAreaCoordinates
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! The product of two nondegenerate Gaussian laws has a bounded
planar density. Annulus area gives a linear concentration bound. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

def gaussianPairSquaredNormDensityBound (v w : ℝ≥0) : ℝ :=
  gaussianRealDensityUpperBound v*gaussianRealDensityUpperBound w*Real.pi

theorem gaussianPairSquaredNormDensityBound_pos {v w : ℝ≥0} (hv : 0 < v) (hw : 0 < w) :
    0 < gaussianPairSquaredNormDensityBound v w := by
  unfold gaussianPairSquaredNormDensityBound gaussianRealDensityUpperBound
  positivity

theorem volume_squaredNorm_pair_preimage_Ioc_le (x : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (volume : Measure (ℝ × ℝ)) ((fun p : ℝ × ℝ ↦ p.1^2+p.2^2) ⁻¹' Ioc x (x+ε)) ≤
      ENNReal.ofReal (Real.pi*ε) := by
  let F (p : ℝ × ℝ) := p.1^2+p.2^2
  let S := F ⁻¹' Ioc x (x+ε)
  have hS : MeasurableSet S := (show Measurable F by fun_prop) measurableSet_Ioc
  let E := Complex.measurableEquivRealProd
  have he : E ⁻¹' S = radialArea ⁻¹' Ioc (Real.pi*x) (Real.pi*(x+ε)) := by
    ext z
    have hF : F (E z) = ‖z‖^2 := by
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
      change z.re^2+z.im^2 = _
      ring
    change F (E z) ∈ Ioc x (x+ε) ↔ radialArea z ∈ Ioc (Real.pi*x) (Real.pi*(x+ε))
    rw [hF,radialArea,mem_Ioc,mem_Ioc,mul_lt_mul_iff_right₀ Real.pi_pos,mul_le_mul_iff_right₀ Real.pi_pos]
  change volume S ≤ _
  rw [← Complex.volume_preserving_equiv_real_prod.map_eq,Measure.map_apply E.measurable hS,he,
    ← Measure.map_apply continuous_radialArea.measurable measurableSet_Ioc,volume_map_radialArea,
    Measure.restrict_apply measurableSet_Ioc]
  calc
    _ ≤ volume (Ioc (Real.pi*x) (Real.pi*(x+ε))) := measure_mono inter_subset_left
    _ = _ := by rw [Real.volume_Ioc]; congr 1; ring

set_option maxHeartbeats 10000000 in
theorem gaussianReal_prod_squaredNorm_Ioc_le (m n : ℝ) {v w : ℝ≥0} (hv : v ≠ 0) (hw : w ≠ 0)
    (x : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ((gaussianReal m v).prod (gaussianReal n w))
      ((fun p : ℝ × ℝ ↦ p.1^2+p.2^2) ⁻¹' Ioc x (x+ε)) ≤
        ENNReal.ofReal (gaussianPairSquaredNormDensityBound v w*ε) := by
  let F (p : ℝ × ℝ) := p.1^2+p.2^2
  let S := F ⁻¹' Ioc x (x+ε)
  let C := gaussianRealDensityUpperBound v*gaussianRealDensityUpperBound w
  have hC : 0 ≤ C := by unfold C gaussianRealDensityUpperBound; positivity
  have hS : MeasurableSet S := (show Measurable F by fun_prop) measurableSet_Ioc
  have hD (p : ℝ × ℝ) : gaussianPDF m v p.1*gaussianPDF n w p.2 ≤ ENNReal.ofReal C := by
    unfold C
    rw [gaussianPDF_def,gaussianPDF_def,ENNReal.ofReal_mul (by unfold gaussianRealDensityUpperBound; positivity)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (gaussianPDFReal_le_densityUpperBound _ _ _))
      (ENNReal.ofReal_le_ofReal (gaussianPDFReal_le_densityUpperBound _ _ _))
  change ((gaussianReal m v).prod (gaussianReal n w)) S ≤ _
  rw [gaussianReal_of_var_ne_zero _ hv,gaussianReal_of_var_ne_zero _ hw,
    MeasureTheory.prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    withDensity_apply _ hS]
  change (∫⁻ p in S, gaussianPDF m v p.1*gaussianPDF n w p.2) ≤ _
  calc
    _ ≤ ∫⁻ _p in S, ENNReal.ofReal C := lintegral_mono hD
    _ = ENNReal.ofReal C*(volume : Measure (ℝ × ℝ)) S := by
      rw [lintegral_const,Measure.restrict_apply_univ]
    _ ≤ ENNReal.ofReal C*ENNReal.ofReal (Real.pi*ε) :=
      mul_le_mul' le_rfl (volume_squaredNorm_pair_preimage_Ioc_le x hε)
    _ = _ := by rw [← ENNReal.ofReal_mul hC,← mul_assoc]; rfl

end NHBandPoisson
