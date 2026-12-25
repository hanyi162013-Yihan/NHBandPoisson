module

public import NHBandPoisson.GaussianPairFromSum
public import NHBandPoisson.MeasureTotalVariationBoundedIntegral
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Characteristic functions of a finite set of coordinates, and
their exact factorization under Gaussian coordinate resampling. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Topology

namespace NHBandPoisson

theorem norm_integral_complex_sub_le_mul_tvDist_of_bound
    {X : Type*} [MeasurableSpace X] (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {F : X → ℂ} {M : ℝ} (hF : Measurable F) (hM : ∀ x, ‖F x‖ ≤ M) :
    ‖(∫ x, F x ∂P)-(∫ x, F x ∂Q)‖ ≤ (2*M)*tvDist P Q := by
  have hI (μ : Measure X) [IsFiniteMeasure μ] : Integrable F μ :=
    Integrable.of_bound hF.aestronglyMeasurable M (ae_of_all _ hM)
  have hRe := abs_integral_sub_le_mul_tvDist_of_bound P Q
    (Complex.continuous_re.measurable.comp hF) (fun x ↦ (Complex.abs_re_le_norm (F x)).trans (hM x))
  have hIm := abs_integral_sub_le_mul_tvDist_of_bound P Q
    (Complex.continuous_im.measurable.comp hF) (fun x ↦ (Complex.abs_im_le_norm (F x)).trans (hM x))
  have h := Complex.norm_le_abs_re_add_abs_im ((∫ x, F x ∂P)-(∫ x, F x ∂Q))
  have hReInt (μ : Measure X) [IsFiniteMeasure μ] :
      (∫ x, (F x).re ∂μ) = (∫ x, F x ∂μ).re := integral_re (hI μ)
  have hImInt (μ : Measure X) [IsFiniteMeasure μ] :
      (∫ x, (F x).im ∂μ) = (∫ x, F x ∂μ).im := integral_im (hI μ)
  simp only [Complex.sub_re,Complex.sub_im,← hReInt P,← hReInt Q,← hImInt P,← hImInt Q] at h
  refine h.trans ((add_le_add hRe hIm).trans_eq ?_)
  ring

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

def finiteCoordinateSum (s : Finset ι) (t : ι → ℝ) (x : E) : ℝ :=
  ∑ j ∈ s, t j*x j

def finiteCoordinateCharacteristic (μ : Measure E) (s : Finset ι) (t : ι → ℝ) : ℂ :=
  ∫ x, Complex.exp ((finiteCoordinateSum s t x : ℂ)*Complex.I) ∂μ

omit [Fintype ι] in
theorem continuous_finiteCoordinateSum (s : Finset ι) (t : ι → ℝ) :
    Continuous (finiteCoordinateSum s t) := by
  unfold finiteCoordinateSum
  exact continuous_finsetSum _ fun j _ ↦ (PiLp.continuous_apply 2 _ j).const_mul _

theorem norm_finiteCoordinateCharacteristic_sub_le (P Q : Measure E)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (s : Finset ι) (t : ι → ℝ) :
    ‖finiteCoordinateCharacteristic P s t-finiteCoordinateCharacteristic Q s t‖ ≤
      2*tvDist P Q := by
  unfold finiteCoordinateCharacteristic
  convert norm_integral_complex_sub_le_mul_tvDist_of_bound P Q (M := 1)
    (F := fun x ↦ Complex.exp ((finiteCoordinateSum s t x : ℂ)*Complex.I)) ?_ ?_ using 1
  · rw [mul_one]
  · exact ((Complex.continuous_ofReal.comp (continuous_finiteCoordinateSum s t)).mul_const _).cexp.measurable
  · exact fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le

def gaussianCoordinateResample (v : ℝ≥0) (a : ι → ℝ) (R : ProbabilityMeasure E) :
    ProbabilityMeasure E :=
  ((centeredGaussianProbability v).prod R).map
    (fun p : ℝ × E ↦ p.1 • WithLp.toLp 2 a+p.2)

theorem finiteCoordinateCharacteristic_gaussianCoordinateResample (v : ℝ≥0)
    (a : ι → ℝ) (R : ProbabilityMeasure E) (s : Finset ι) (t : ι → ℝ) :
    finiteCoordinateCharacteristic (gaussianCoordinateResample v a R) s t =
      charFun (gaussianReal 0 v) (∑ j ∈ s, t j*a j) *
        finiteCoordinateCharacteristic (R : Measure E) s t := by
  let F (p : ℝ × E) := p.1 • WithLp.toLp 2 a+p.2
  have hF : Measurable F :=
    ((continuous_fst.smul continuous_const).add continuous_snd).measurable
  let X (x : E) := Complex.exp ((finiteCoordinateSum s t x : ℂ)*Complex.I)
  have hX : Measurable X :=
    ((Complex.continuous_ofReal.comp (continuous_finiteCoordinateSum s t)).mul_const _).cexp.measurable
  change (∫ x, X x ∂((gaussianReal 0 v).prod (R : Measure E)).map F) = _
  rw [integral_map hF.aemeasurable hX.aestronglyMeasurable,charFun_apply_real]
  have hSplit (p : ℝ × E) :
      finiteCoordinateSum s t (F p) = (∑ j ∈ s, t j*a j)*p.1+finiteCoordinateSum s t p.2 := by
    simp only [finiteCoordinateSum,F,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
      mul_add,Finset.sum_add_distrib,Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  dsimp [X]
  simp_rw [hSplit,Complex.ofReal_add,add_mul,Complex.exp_add,Complex.ofReal_mul]
  exact integral_prod_mul (μ := gaussianReal 0 v) (ν := (R : Measure E))
    (fun x : ℝ ↦ Complex.exp (((∑ j ∈ s, t j*a j : ℝ):ℂ)*(x:ℂ)*Complex.I))
    (fun y : E ↦ Complex.exp ((finiteCoordinateSum s t y : ℂ)*Complex.I))

omit [Fintype ι] in
theorem finiteCoordinateCharacteristic_insert_of_ae_zero [DecidableEq ι]
    (R : ProbabilityMeasure E) (s : Finset ι) (t : ι → ℝ) {i : ι} (hi : i ∉ s)
    (hR : ∀ᵐ x ∂(R : Measure E), x i = 0) :
    finiteCoordinateCharacteristic (R : Measure E) (insert i s) t =
      finiteCoordinateCharacteristic (R : Measure E) s t := by
  apply integral_congr_ae
  filter_upwards [hR] with x hx
  simp only [finiteCoordinateSum,Finset.sum_insert hi,hx,mul_zero,zero_add]

theorem finiteCoordinateCharacteristic_univ (μ : Measure E) (t : E) :
    finiteCoordinateCharacteristic μ Finset.univ (fun j ↦ t j) = charFun μ t := rfl

end NHBandPoisson
