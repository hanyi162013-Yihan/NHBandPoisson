module

public import NHBandPoisson.OpenPathFlatLinearExponentialMoments
public import NHBandPoisson.PositiveDensityMoments
public import NHBandPoisson.OpenPathCompensatedGaussianLimit
public import Mathlib.MeasureTheory.Measure.Tilted

/-! The flat Gaussian times an exponential linear weight has the exact
translated Gaussian normalization and path readout. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix BigOperators ENNReal

namespace NHBandPoisson

def openPathFlatLinearTiltedWeight {n : ℕ} (q : ℝ) (v x : Fin (n + 1) → ℝ) : ℝ :=
  openPathFlatGaussianWeight q x * Real.exp (v ⬝ᵥ x)

theorem measurable_openPathFlatLinearTiltedWeight {n : ℕ} (q : ℝ) (v : Fin (n + 1) → ℝ) :
    Measurable (openPathFlatLinearTiltedWeight q v) := by
  apply (measurable_openPathFlatGaussianWeight q n).mul
  unfold dotProduct
  fun_prop

theorem openPathFlatLinearTiltedWeight_pos {n : ℕ} (q : ℝ) (v x : Fin (n + 1) → ℝ) :
    0 < openPathFlatLinearTiltedWeight q v x := mul_pos (Real.exp_pos _) (Real.exp_pos _)

theorem openPathFlatLinearTiltedWeight_integral_eq {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    {n : ℕ} (v : Fin (n + 1) → ℝ) :
    let g := openPathFlatGaussianWeight (n := n) q
    let d := openPathFlatLinearTiltedWeight q v
    Integrable d ∧ (∫ x, d x) = (∫ x, g x) *
      Real.exp ((v ⬝ᵥ ((openPathFlatPrecision q n)⁻¹ *ᵥ v)) / 2) := by
  intro g d
  let μ := (openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp)
  let w (x : Fin (n + 1) → ℝ) := Real.exp (v ⬝ᵥ x)
  have hgM := measurable_openPathFlatGaussianWeight q n
  have hgI := integrable_openPathFlatGaussianWeight hq hq' n
  have hg₀ (x : Fin (n + 1) → ℝ) : 0 < g x := Real.exp_pos _
  have hμ : μ = (normalizedPositiveDensityLaw volume g hgM hgI hg₀ : Measure _) :=
    openPathFlatQuadraticIncrementLaw_ofLp_eq_normalized_density hq hq' n hgI
  have h := openPathFlatGaussian_linearExpMoment hq hq' v 1
  simp only [one_mul, one_pow, mul_one] at h
  have hW : Integrable w μ := h.1
  have hInt := integrable_mul_normalizedPositiveDensityLaw volume hgM hgI hg₀ (hμ ▸ hW)
  rw [← hμ, h.2] at hInt
  exact hInt

theorem integrable_openPathFlatLinearTiltedWeight {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    {n : ℕ} (v : Fin (n + 1) → ℝ) :
    Integrable (openPathFlatLinearTiltedWeight q v) :=
  (openPathFlatLinearTiltedWeight_integral_eq hq hq' v).1

def openPathFlatLinearTiltedIncrementLaw {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    {n : ℕ} (v : Fin (n + 1) → ℝ) : ProbabilityMeasure (Fin (n + 1) → ℝ) :=
  normalizedPositiveDensityLaw volume (openPathFlatLinearTiltedWeight q v)
    (measurable_openPathFlatLinearTiltedWeight q v) (integrable_openPathFlatLinearTiltedWeight hq hq' v)
    (openPathFlatLinearTiltedWeight_pos q v)

theorem openPathFlatLinearTiltedIncrementLaw_eq_tilted {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    {n : ℕ} (v : Fin (n + 1) → ℝ) :
    (openPathFlatLinearTiltedIncrementLaw hq hq' v : Measure _) =
      ((openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp)).tilted (fun x ↦ v ⬝ᵥ x) := by
  let g := openPathFlatGaussianWeight (n := n) q
  let w (x : Fin (n + 1) → ℝ) := Real.exp (v ⬝ᵥ x)
  let d := openPathFlatLinearTiltedWeight q v
  let μ := (openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp)
  let Z := ∫ x, g x
  let Z' := ∫ x, d x
  let A := ∫ x, w x ∂μ
  have hgM := measurable_openPathFlatGaussianWeight q n
  have hgI := integrable_openPathFlatGaussianWeight hq hq' n
  have hg₀ (x : Fin (n + 1) → ℝ) : 0 < g x := Real.exp_pos _
  have hw : Measurable w := by unfold w dotProduct; fun_prop
  have hμ : μ = (normalizedPositiveDensityLaw volume g hgM hgI hg₀ : Measure _) :=
    openPathFlatQuadraticIncrementLaw_ofLp_eq_normalized_density hq hq' n hgI
  have hZ : 0 < Z := integral_pos_of_measurable_pos volume hgM hgI hg₀
  have hA : 0 < A := by
    unfold A w
    rw [show (∫ x, Real.exp (v ⬝ᵥ x) ∂μ) = _ from
      by simpa only [one_mul, one_pow, mul_one] using
        (openPathFlatGaussian_linearExpMoment hq hq' v 1).2]
    positivity
  have hZA : Z' = Z * A := by
    unfold A
    rw [hμ, integral_normalizedPositiveDensityLaw_eq_div volume hgM hgI hg₀ w]
    change Z' = Z * (Z' / Z)
    field_simp [hZ.ne']
  unfold openPathFlatLinearTiltedIncrementLaw
  change volume.withDensity (fun x ↦ ENNReal.ofReal (d x / Z')) =
    μ.withDensity (fun x ↦ ENNReal.ofReal (w x / A))
  rw [hμ]
  change _ = (volume.withDensity (fun x ↦ ENNReal.ofReal (g x / Z))).withDensity
    (fun x ↦ ENNReal.ofReal (w x / A))
  rw [← withDensity_mul volume ((hgM.div_const Z).ennreal_ofReal) ((hw.div_const A).ennreal_ofReal)]
  congr 1
  funext x
  change ENNReal.ofReal (d x / Z') = ENNReal.ofReal (g x / Z) * ENNReal.ofReal (w x / A)
  rw [← ENNReal.ofReal_mul (div_nonneg (hg₀ x).le hZ.le), hZA]
  congr 1
  exact mul_div_mul_comm (g x) (w x) Z A

private theorem map_tilted_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (μ : Measure X) {f : Y → ℝ} (hf : Measurable f) :
    (μ.tilted (f ∘ e)).map e = (μ.map e).tilted f := by
  ext S hS
  rw [Measure.map_apply e.measurable hS, tilted_apply_eq_ofReal_integral' _ (e.measurable hS),
    tilted_apply_eq_ofReal_integral' _ hS, setIntegral_map_equiv e]
  have h := integral_map (μ := μ) e.measurable.aemeasurable (Real.measurable_exp.comp hf).aestronglyMeasurable
  simp only [Function.comp_apply] at h ⊢
  rw [h]

theorem openPathFlatLinearTiltedIncrementLaw_eq_map_add {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    {n : ℕ} (v : Fin (n + 1) → ℝ) :
    (openPathFlatLinearTiltedIncrementLaw hq hq' v : Measure _) =
      (openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ (x + openPathFlatLinearTiltShift q v).ofLp) := by
  let e := (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm
  let f (x : Fin (n + 1) → ℝ) := v ⬝ᵥ x
  have hf : Measurable f := by unfold f dotProduct; fun_prop
  rw [openPathFlatLinearTiltedIncrementLaw_eq_tilted]
  change (((openPathFlatQuadraticIncrementLaw q 1 n).map e).tilted f) = _
  rw [← map_tilted_measurableEquiv e _ hf]
  have hTilt := multivariateGaussian_zero_tilted_linear (posDef_openPathFlatPrecision hq hq' n).inv v
  have hLaw : openPathFlatQuadraticIncrementLaw q 1 n =
      multivariateGaussian 0 (openPathFlatPrecision q n)⁻¹ := by
    unfold openPathFlatQuadraticIncrementLaw
    rw [inv_one, one_smul]
  rw [hLaw]
  change ((multivariateGaussian 0 (openPathFlatPrecision q n)⁻¹).tilted
    (fun x ↦ v ⬝ᵥ x.ofLp)).map e = _
  rw [hTilt, Measure.map_map e.measurable (by fun_prop)]
  rfl

theorem openPathFlatLinearTiltedIncrementLaw_map_path {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    {n : ℕ} (v : Fin (n + 1) → ℝ) :
    (openPathFlatLinearTiltedIncrementLaw hq hq' v).map
      (quadraticOpenInterpolatedPath n (Real.sqrt (1 / ((n + 1 : ℕ) : ℝ))) ∘ WithLp.toLp 2) =
      openPathFlatLinearTiltedPathLaw q v := by
  let e := (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm
  let T := quadraticOpenInterpolatedPath n (Real.sqrt (1 / ((n + 1 : ℕ) : ℝ)))
  let f (x : Fin (n + 1) → ℝ) := v ⬝ᵥ x
  have hf : Measurable f := by unfold f dotProduct; fun_prop
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, openPathFlatLinearTiltedIncrementLaw_eq_tilted,
    openPathFlatLinearTiltedPathLaw_eq_readout hq hq' v]
  change (((openPathFlatQuadraticIncrementLaw q 1 n).map e).tilted f).map (T ∘ e.symm) =
    ((openPathFlatQuadraticIncrementLaw q 1 n).tilted (f ∘ e)).map T
  rw [← map_tilted_measurableEquiv e _ hf, Measure.map_map (T.continuous.measurable.comp e.symm.measurable)
    e.measurable, Function.comp_assoc, MeasurableEquiv.symm_comp_self, Function.comp_id]

end NHBandPoisson
