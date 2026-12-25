module

public import NHBandPoisson.PoissonDirectionJacobian
public import NHBandPoisson.PoissonDirectionLine

/-! Section 6.2, Step 1(b). The law of the null line of a shifted rectangular
Gaussian array has an exponential tilt and a cofactor quadratic form. The
mixing measure is the image of an independent copy of the array. The identity
is valid for every nonnegative measurable homogeneous test. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

open scoped ComplexConjugate NNReal

variable {J : Type*} [Fintype J] [DecidableEq J] {p : J} {W : ℕ}


def directionCofactorLaw (M : DirectionArray p) : Measure (J → ℂ) :=
  (directionChartFactor p * (gaussianProjectiveChartConstant (Fintype.card (RowOffPin p)))⁻¹) •
    (directionArrayLaw p).map (fun Z ↦ directionCofactor (Z+M))

theorem DirectionSpectrum.integral {M : DirectionArray p} {b : J → ℝ} (hs : DirectionSpectrum W M b)
    {f : (J → ℂ) → ℝ≥0∞} (hf : Measurable f)
    (hdeg : ∀ t : ℂ, t ≠ 0 → ∀ v, f (t • v) = f v) :
    (∫⁻ Z, f (directionNull (Z+M)) ∂directionArrayLaw p) =
      ∫⁻ d, ∫⁻ v, directionDensity W b d v * f v ∂directionGaussian J ∂directionCofactorLaw M := by
  let H (d v : J → ℂ) := directionDensity W b d v * f v
  have hH : Measurable (Function.uncurry H) :=
    (measurable_directionDensity b).mul (hf.comp measurable_snd)
  have hm : Measurable (fun d ↦ ∫⁻ v,H d v ∂directionGaussian J) := hH.lintegral_prod_right'
  have hco : Measurable (fun Z ↦ directionCofactor (Z+M)) :=
    ((continuous_directionCofactor p).comp (continuous_id.add continuous_const)).measurable
  let C := gaussianProjectiveChartConstant (Fintype.card (RowOffPin p))
  have h0 : C ≠ 0 := gaussianProjectiveChartConstant_ne_zero _
  have ht : C ≠ ∞ := gaussianProjectiveChartConstant_ne_top _
  rw [hs.chart hf,directionCofactorLaw,lintegral_smul_measure,smul_eq_mul,
    lintegral_map hm hco]
  simp_rw [show ∀ d,(∫⁻ v,H d v ∂directionGaussian J) =
    C * ∫⁻ x, directionChartJac x * H d (directionPoint p x) from
      fun d ↦ directionDensity_chart p b d hf hdeg]
  rw [lintegral_const_mul' C _ ht,← mul_assoc, mul_assoc (directionChartFactor p) C⁻¹ C,
    ENNReal.inv_mul_cancel h0 ht,mul_one]

variable {n : ℕ} {a : Fin n} {m : ℕ}

def DirectionNullLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u : Ω → DirectionWindow W a) (w : ℂ) : Prop :=
  ∃ m : ℕ, W ≤ m+1+1 ∧
    ∃ (p : Fin (m+1)) (V : Matrix (RevisedCoreIndex W a) (Fin (m+1)) ℂ)
      (M : DirectionArray p) (b : Fin (m+1) → ℝ),
    Vᴴ * V = 1 ∧ (∀ j, 0 ≤ b j) ∧ DirectionSpectrum W M b ∧
    (∀ v, directionAverage b v ≤ directionEnergy w (WithLp.toLp 2 (V *ᵥ v))) ∧
    ∃ Z : Ω → DirectionArray p, MeasurePreserving Z μ (directionArrayLaw p) ∧
      ∀ᵐ x ∂μ, ∃ v : Fin (m+1) → ℂ, v ≠ 0 ∧ (Z x + M) *ᵥ v = 0 ∧
        u x = WithLp.toLp 2 (V *ᵥ v)

theorem DirectionNullLaw.line {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Ω → DirectionWindow W a} {w : ℂ} (h : DirectionNullLaw μ u w) :
    DirectionLineLaw μ u w := by
  obtain ⟨k,hw,p,V,M,b,hV,hb,hs,hE,Z,hZ,hker⟩ := h
  refine ⟨k,hw,V,b,directionCofactorLaw M,hV,hb,hE,?_⟩
  intro f hf hdeg
  let g (v : Fin (k+1) → ℂ) := f (WithLp.toLp 2 (V *ᵥ v))
  have hg : Measurable g := hf.comp ((PiLp.continuous_toLp 2
    (fun _ : RevisedCoreIndex W a ↦ ℂ)).comp
      (continuous_const.matrix_mulVec continuous_id)).measurable
  have hgn (t : ℂ) (ht : t ≠ 0) (v : Fin (k+1) → ℂ) : g (t • v) = g v := by
    unfold g
    rw [Matrix.mulVec_smul,WithLp.toLp_smul]
    exact hdeg t ht _
  refine Eq.trans ?_ (hs.integral hg hgn)
  have hm : Measurable (fun Y ↦ g (directionNull (Y+M))) :=
    hg.comp ((measurable_directionNull p).comp (continuous_id.add continuous_const).measurable)
  rw [← hZ.lintegral_comp hm]
  apply lintegral_congr_ae
  filter_upwards [hker,hZ.quasiMeasurePreserving.ae (ae_directionMinor M)] with x hx ht
  obtain ⟨v,hv,hk,hu⟩ := hx
  have he := directionNull_unique (Z x+M) ht v hk
  have hp : v p ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at he
    exact hv he
  rw [hu]
  change g v = _
  exact (congrArg g he).trans (hgn _ hp _)

end NHBandPoisson

