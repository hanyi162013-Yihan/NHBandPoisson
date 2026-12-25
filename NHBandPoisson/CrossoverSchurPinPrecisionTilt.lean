module

public import NHBandPoisson.CrossoverSchurPinGaussianGrowthTail

/-! Quadratic tilting preserves the centered complex Gaussian and
subtracts the tilt coefficient from its precision. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

def crossoverSchurPinGaussian (a : ℝ) : Measure ℂ :=
  circularGaussian (Real.toNNReal ((2*a)⁻¹))

theorem crossoverSchurPinGaussian_eq_density {a : ℝ} (ha : 0<a) :
    crossoverSchurPinGaussian a = volume.withDensity
      (fun u : ℂ ↦ ENNReal.ofReal ((a/Real.pi)*Real.exp (-a*‖u‖^2))) := by
  let σ := Real.toNNReal ((2*a)⁻¹)
  have hs : 0<σ := Real.toNNReal_pos.mpr (by positivity)
  have he : (σ:ℝ)=(2*a)⁻¹ := Real.coe_toNNReal _ (by positivity)
  rw [crossoverSchurPinGaussian,circularGaussian_eq_withDensity hs.ne']
  congr 1
  funext u
  rw [circularGaussianDensity_eq_ofReal hs]
  change ENNReal.ofReal ((2*Real.pi*(σ:ℝ))⁻¹*Real.exp (-‖u‖^2/(2*(σ:ℝ))))=_
  rw [he]
  congr 2
  · field_simp [Real.pi_ne_zero]
  · congr 1
    field_simp

theorem crossoverSchurPinGaussian_quadraticTilt {a b : ℝ} (ha : 0<a) (hb : b<a) :
    (crossoverSchurPinGaussian a).withDensity (fun u : ℂ ↦ ENNReal.ofReal (Real.exp (b*‖u‖^2))) =
      ENNReal.ofReal (a/(a-b)) • crossoverSchurPinGaussian (a-b) := by
  have hc := sub_pos.mpr hb
  have hm (d : ℝ) : Measurable (fun u : ℂ ↦ ENNReal.ofReal ((d/Real.pi)*Real.exp (-d*‖u‖^2))) := by fun_prop
  have hw : Measurable (fun u : ℂ ↦ ENNReal.ofReal (Real.exp (b*‖u‖^2))) := by fun_prop
  rw [crossoverSchurPinGaussian_eq_density ha,crossoverSchurPinGaussian_eq_density hc,
    ← withDensity_mul _ (hm a) hw,← withDensity_smul _ (hm _)]
  congr 1
  funext u
  simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (div_nonneg ha.le hc.le),mul_assoc,← Real.exp_add]
  congr 1
  have h : a/Real.pi=(a/(a-b))*((a-b)/Real.pi) := by field_simp
  rw [h,mul_assoc]
  congr 3
  ring

theorem crossoverSchurPinGaussian_tail {a R : ℝ} (ha : 0<a) (hR : 0≤R) :
    crossoverSchurPinGaussian a {v : ℂ | R < ‖v‖} = ENNReal.ofReal (Real.exp (-a*R^2)) := by
  let σ := Real.toNNReal ((2*a)⁻¹)
  have hs : 0<σ := Real.toNNReal_pos.mpr (by positivity)
  have he : (σ:ℝ)=(2*a)⁻¹ := Real.coe_toNNReal _ (by positivity)
  have ht := circularGaussian_measure_norm_gt hs (R:ℂ)
  rw [Complex.norm_real,Real.norm_of_nonneg hR,he] at ht
  refine ht.trans (congrArg ENNReal.ofReal (congrArg Real.exp ?_))
  field_simp

theorem setLIntegral_crossoverSchurPinGaussian_quadraticGrowth {a b H : ℝ} (ha : 0<a) (hb : b<a)
    (hH : 0≤H) (f : ℂ → ℝ) (hf : ∀ u, f u ≤ H*Real.exp (b*‖u‖^2))
    (D : Set ℂ) (hD : MeasurableSet D) :
    (∫⁻ u in D, ENNReal.ofReal (f u) ∂crossoverSchurPinGaussian a) ≤
      ENNReal.ofReal (H*(a/(a-b))) * crossoverSchurPinGaussian (a-b) D := by
  let w (u : ℂ) := ENNReal.ofReal (Real.exp (b*‖u‖^2))
  have hm : Measurable w := by dsimp [w]; fun_prop
  calc
    _ ≤ ∫⁻ u in D, ENNReal.ofReal H*w u ∂crossoverSchurPinGaussian a := by
      apply lintegral_mono
      intro u
      simpa only [w,ENNReal.ofReal_mul hH] using ENNReal.ofReal_le_ofReal (hf u)
    _ = ENNReal.ofReal H * ((crossoverSchurPinGaussian a).withDensity w) D := by
      rw [lintegral_const_mul _ hm,withDensity_apply _ hD]
    _ = _ := by
      rw [show (crossoverSchurPinGaussian a).withDensity w = _ from crossoverSchurPinGaussian_quadraticTilt ha hb,
        Measure.smul_apply,smul_eq_mul,ENNReal.ofReal_mul hH,mul_assoc]

end NHBandPoisson
