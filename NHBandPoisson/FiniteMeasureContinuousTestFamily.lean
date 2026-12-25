module

public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import NHBandPoisson.ProbabilityMeasureContinuousKernel

/-! Weakly continuous finite measures can be tested by a jointly
continuous parameter-dependent function with a locally uniform
second moment. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction Topology

namespace NHBandPoisson

variable {P X : Type*} [MetricSpace P] [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P]
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [Nonempty X]

theorem continuous_integral_finiteMeasure_boundedContinuousTestFamily
    (μ : P→FiniteMeasure X) (hμ : Continuous μ) (f : P×X→ᵇℝ) :
    Continuous (fun p ↦ ∫ x,f (p,x) ∂(μ p:Measure X)) := by
  let H (p : P) := ∫ x,f (p,x) ∂(μ p:Measure X)
  let J (p : P) := ∫ z,f z ∂((diracProba p).prod (μ p).normalize:Measure (P×X))
  have hEq (p : P) : H p=((μ p).mass:ℝ)*J p := by
    have hF : Measurable (Prod.mk p : X→P×X) := measurable_const.prodMk measurable_id
    unfold H J
    rw [ProbabilityMeasure.toMeasure_prod,show (diracProba p:Measure P)=Measure.dirac p from rfl,
      Measure.dirac_prod,integral_map hF.aemeasurable
        f.continuous.measurable.aestronglyMeasurable]
    conv_lhs => rw [(μ p).self_eq_mass_smul_normalize]
    rw [FiniteMeasure.toMeasure_smul,integral_smul_nnreal_measure]
    rfl
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hzero : μ p=0
  · have hP (q : P) : ‖H q‖≤‖f‖*((μ q).mass:ℝ) := by
      have := norm_integral_le_of_norm_le_const (μ:=(μ q:Measure X))
        (ae_of_all (μ q:Measure X) fun x ↦ f.norm_coe_le_norm (q,x))
      simpa only [H,measureReal_def,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal] using this
    have hHp : H p=0 := by unfold H; simp [hzero]
    have hMass : Tendsto (fun q ↦ ‖f‖*((μ q).mass:ℝ)) (𝓝 p) (𝓝 0) := by
      simpa [hzero] using tendsto_const_nhds.mul (NNReal.continuous_coe.tendsto _ |>.comp (hμ.tendsto p).mass)
    change Tendsto H (𝓝 p) (𝓝 (H p))
    rw [hHp]
    exact squeeze_zero_norm hP hMass
  · have hNorm : ContinuousAt (fun q ↦ (μ q).normalize) p :=
      FiniteMeasure.tendsto_normalize_of_tendsto (hμ.tendsto p) hzero
    have hJ : ContinuousAt J p := by
      exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).continuousAt.comp
        (ProbabilityMeasure.continuous_prod.continuousAt.comp
          (continuous_diracProba.continuousAt.prodMk hNorm))
    change ContinuousAt H p
    rw [show H=(fun q ↦ ((μ q).mass:ℝ)*J q) from funext hEq]
    exact (NNReal.continuous_coe.continuousAt.comp (hμ.tendsto p).mass).mul hJ

theorem continuous_integral_finiteMeasure_testFamily_of_locally_bounded_sq
    (μ : P→FiniteMeasure X) (hμ : Continuous μ) (f : P×X→ℝ) (hf : Continuous f)
    (hBound : ∀ p, ∃ M : ℝ, 0≤M ∧ ∀ᶠ q in 𝓝 p,
      Integrable (fun x ↦ ‖f (q,x)‖^2) (μ q:Measure X) ∧
      (∫ x,‖f (q,x)‖^2 ∂(μ q:Measure X))≤M) :
    Continuous (fun p ↦ ∫ x,f (p,x) ∂(μ p:Measure X)) := by
  apply continuous_of_locally_uniform_approx_of_continuousAt
  intro p U hU
  obtain ⟨ε,hε,hU⟩ := Metric.mem_uniformity_dist.mp hU
  obtain ⟨M,hM,hMom⟩ := hBound p
  let N := (M+1)/ε
  have hN : 0<N := by unfold N; positivity
  let g (z : P×X) := (N/(N+‖f z‖))*f z
  have hg : Continuous g := by
    unfold g
    exact (continuous_const.div (continuous_const.add hf.norm) (fun z ↦
      (add_pos_of_pos_of_nonneg hN (norm_nonneg (f z))).ne')).mul hf
  have hCap (z : P×X) : ‖g z‖≤N := by
    have hden : 0<N+‖f z‖ := by positivity
    unfold g
    rw [norm_mul,Real.norm_of_nonneg (div_nonneg hN.le hden.le),div_mul_eq_mul_div,div_le_iff₀ hden]
    nlinarith only [sq_nonneg N]
  let G := BoundedContinuousFunction.mkOfBound ⟨g,hg⟩ (2*N)
    (BoundedContinuousFunction.dist_le_two_norm' hCap)
  let F (q : P) := ∫ x,G (q,x) ∂(μ q:Measure X)
  refine ⟨_,hMom,F,(continuous_integral_finiteMeasure_boundedContinuousTestFamily μ hμ G).continuousAt,?_⟩
  intro q hq
  have hF : Integrable (fun x ↦ f (q,x)) (μ q:Measure X) := by
    apply ((integrable_const (1:ℝ)).add hq.1).mono'
    · exact (hf.comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable
    · exact ae_of_all _ fun x ↦ by dsimp; nlinarith only [sq_nonneg (‖f (q,x)‖-1)]
  have hG : Integrable (fun x : X ↦ G (q,x)) (μ q:Measure X) :=
    (BoundedContinuousFunction.mkOfBound
      ⟨fun x ↦ G (q,x),G.continuous.comp (continuous_const.prodMk continuous_id)⟩ (2*N)
      (fun a b ↦ BoundedContinuousFunction.dist_le_two_norm' hCap (q,a) (q,b))).integrable _
  apply hU
  rw [dist_eq_norm,← integral_sub hF hG]
  have hErr (z : P×X) : ‖f z-G z‖≤‖f z‖^2/N := by
    have hden : 0<N+‖f z‖ := by positivity
    change ‖f z-g z‖≤_
    unfold g
    rw [show f z-(N/(N+‖f z‖))*f z=(‖f z‖/(N+‖f z‖))*f z by field_simp; ring,
      norm_mul,Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hden.le),
      div_mul_eq_mul_div,← pow_two]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hN (le_add_of_nonneg_right (norm_nonneg _))
  refine (norm_integral_le_of_norm_le (hq.1.div_const N)
    (ae_of_all _ fun x ↦ hErr (q,x))).trans_lt ?_
  rw [integral_div]
  apply (div_le_div_of_nonneg_right hq.2 hN.le).trans_lt
  rw [div_lt_iff₀ hN]
  unfold N
  field_simp
  linarith

end NHBandPoisson
