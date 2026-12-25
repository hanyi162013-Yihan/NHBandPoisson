module

public import NHBandPoisson.PoissonDirectionSlice
public import NHBandPoisson.PoissonDirectionTransfer

/-! The conditional tangent determinant supplies one more inverse power of
the squared length of the chart vector. Together with the row densities
this gives exactly the power in the projective volume element. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

open scoped ComplexConjugate NNReal

variable {J : Type*} [Fintype J] [DecidableEq J] {p : J} {W : ℕ}


def directionChartFactor (p : J) := ENNReal.ofReal (Real.pi⁻¹^Fintype.card (RowOffPin p))

def directionChartJac (x : RowOffPin p → ℂ) :=
  ENNReal.ofReal (directionChartMass x^(Fintype.card (RowOffPin p)+1))

theorem measurable_directionChartJac (p : J) : Measurable (directionChartJac (p:=p)) :=
  (measurable_directionChartMass.pow_const _).ennreal_ofReal

theorem directionChart_product (x : RowOffPin p → ℂ) (b : J → ℝ) (T : DirectionArray p) :
    ENNReal.ofReal ((Real.pi⁻¹ * directionChartMass x)^Fintype.card (RowOffPin p) *
        directionTilt W b (directionPoint p x)) * ENNReal.ofReal (‖(directionTangent T x).det‖^2) =
      directionChartFactor p * (directionChartJac x *
        directionDensity W b (directionCofactor T) (directionPoint p x)) := by
  have hc := (directionChartMass_mem x).1
  have h : 0 ≤ directionTilt W b (directionPoint p x) := Real.exp_nonneg _
  rw [directionTangent_mass,directionChartFactor,directionChartJac,directionDensity,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),mul_pow,pow_succ]
  congr 1
  ring

theorem measurable_directionCofactorDensity (M : DirectionArray p) (b : J → ℝ) :
    Measurable (fun t : DirectionArray p × (RowOffPin p → ℂ) ↦
      directionDensity W b (directionCofactor (t.1+M)) (directionPoint p t.2)) := by
  let G (u : (J → ℂ) × (J → ℂ)) := directionDensity W b u.1 u.2
  have hg : Measurable G := measurable_directionDensity b
  change Measurable (G ∘ (fun t : DirectionArray p × (RowOffPin p → ℂ) ↦
    (directionCofactor (t.1+M),directionPoint p t.2)))
  exact hg.comp (((continuous_directionCofactor p).comp (continuous_fst.add continuous_const)).prodMk
    ((continuous_directionPoint p).comp continuous_snd)).measurable

theorem DirectionSpectrum.slice {M : DirectionArray p} {b : J → ℝ} (hs : DirectionSpectrum W M b)
    (x : RowOffPin p → ℂ) :
    (∫⁻ Y, directionSlice M x Y ∂directionSquareLaw p) =
      directionChartFactor p * ∫⁻ Z, directionChartJac x *
        directionDensity W b (directionCofactor (Z+M)) (directionPoint p x) ∂directionArrayLaw p := by
  rw [directionSlice_regression,hs.density,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ (show directionChartFactor p ≠ ∞ from ENNReal.ofReal_ne_top)]
  exact lintegral_congr fun Z ↦ directionChart_product x b (Z+M)

theorem DirectionSpectrum.chart {M : DirectionArray p} {b : J → ℝ} (hs : DirectionSpectrum W M b)
    {f : (J → ℂ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ Z, f (directionNull (Z+M)) ∂directionArrayLaw p) =
    directionChartFactor p * ∫⁻ Z, ∫⁻ x, directionChartJac x *
      (directionDensity W b (directionCofactor (Z+M)) (directionPoint p x) * f (directionPoint p x))
      ∂volume ∂directionArrayLaw p := by
  let H (Z : DirectionArray p) (x : RowOffPin p → ℂ) :=
    directionChartJac x * directionDensity W b (directionCofactor (Z+M)) (directionPoint p x)
  have hH : Measurable (Function.uncurry H) :=
    ((measurable_directionChartJac p).comp measurable_snd).mul
      (measurable_directionCofactorDensity M b)
  let g (x : RowOffPin p → ℂ) := f (directionPoint p x)
  have hg : Measurable g := hf.comp (continuous_directionPoint p).measurable
  have hm : Measurable (Function.uncurry (fun Z x ↦ H Z x * g x)) :=
    hH.mul (hg.comp measurable_snd)
  change (∫⁻ Z, g (directionOffset (Z+M)) ∂directionArrayLaw p) = _
  rw [directionOffset_integral M hg]
  have hc : directionChartFactor p ≠ ∞ := ENNReal.ofReal_ne_top
  calc
    _ = ∫⁻ x, directionChartFactor p * (∫⁻ Z,H Z x * g x ∂directionArrayLaw p) := by
      apply lintegral_congr
      intro x
      have hmx : Measurable (fun Z ↦ H Z x) := by
        change Measurable (Function.uncurry H ∘ (fun Z ↦ (Z,x)))
        exact hH.comp (measurable_id.prodMk measurable_const)
      rw [hs.slice,lintegral_mul_const (g x) hmx,mul_assoc]
    _ = _ := by
      rw [lintegral_const_mul' _ _ hc,← lintegral_lintegral_swap hm.aemeasurable]
      simp only [H,g,mul_assoc]

end NHBandPoisson

