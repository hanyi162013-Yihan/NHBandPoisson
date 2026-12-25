module

public import NHBandPoisson.PoissonTraceIndependence
public import NHBandPoisson.WeakCommonMarginalTilt
public import NHBandPoisson.ConditionedObservationLaw
public import NHBandPoisson.RingOpenPoissonTraceJointLaw

/-! Events of positive probability in the standardized trace preserve
the Poisson spectrum limit, including Borel events with irregular boundary. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem tendsto_conditionedSnd_of_fixed_first_marginal
    {X Y : Type*} [TopologicalSpace X] [NormalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [BorelSpace (X × Y)]
    (μ : ProbabilityMeasure X) [(μ : Measure X).WeaklyRegular]
    (Q : ProbabilityMeasure Y) {P : ℕ → ProbabilityMeasure (X × Y)}
    (hP : ∀ n, (P n : Measure (X × Y)).map Prod.fst = (μ : Measure X))
    (hT : Tendsto P atTop (𝓝 (μ.prod Q)))
    {E : Set X} (hE : MeasurableSet E) (hMass : (μ : Measure X) E ≠ 0) :
    Tendsto (fun n ↦ conditionedObservationLaw (P n : Measure (X × Y))
      measurable_snd (Prod.fst ⁻¹' E)) atTop (𝓝 Q) := by
  let γ := (μ : Measure X)
  let d := E.indicator (fun _ : X ↦ (1:ℝ))
  let D := (Prod.fst : X × Y → X) ⁻¹' E
  have hD : MeasurableSet D := measurable_fst hE
  have hd : Integrable d γ := (integrable_const _).indicator hE
  have hQ : ((μ.prod Q : ProbabilityMeasure (X × Y)) : Measure (X × Y)).map Prod.fst = γ := by
    change (γ.prod (Q : Measure Y)).map Prod.fst = γ
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  have hPos : γ.real E ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hMass,measure_ne_top _ _⟩
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let b : BoundedContinuousFunction (X × Y) ℝ := f.compContinuous ⟨Prod.snd,continuous_snd⟩
  have h := tendsto_integral_mul_of_fixed_first_marginal hP hQ hT hd b
  change Tendsto (fun n ↦ ∫ p, d p.1*f p.2 ∂(P n : Measure (X × Y))) atTop
    (𝓝 (∫ p, d p.1*f p.2 ∂γ.prod (Q : Measure Y))) at h
  rw [integral_prod_mul,show (∫ x,d x ∂γ) = γ.real E from integral_indicator_one hE] at h
  have hLim : γ.real E * (∫ y, f y ∂(Q : Measure Y)) / γ.real E =
      ∫ y, f y ∂(Q : Measure Y) := by rw [mul_comm, mul_div_cancel_right₀ _ hPos]
  have hDiv := h.div_const (γ.real E)
  rw [hLim] at hDiv
  refine hDiv.congr fun n ↦ ?_
  have hMass' : (P n : Measure (X × Y)) D = γ E := by
    rw [← Measure.map_apply measurable_fst hE,hP n]
  have hInd : (fun p : X × Y ↦ d p.1*f p.2) = D.indicator (fun p ↦ f p.2) := by
    funext p
    by_cases hp : p.1 ∈ E
    · simp only [d,indicator_of_mem hp,one_mul,indicator_of_mem (show p ∈ D from hp)]
    · simp only [d,indicator_of_notMem hp,zero_mul,indicator_of_notMem (show p ∉ D from hp)]
  rw [hInd,integral_indicator hD]
  change _ = ∫ y, f y ∂(conditionedObservationLaw (P n : Measure (X × Y)) measurable_snd D : Measure Y)
  rw [conditionedObservationLaw_toMeasure_of_ne_zero _ _ (hMass'.trans_ne hMass),
    integral_map measurable_snd.aemeasurable f.continuous.measurable.aestronglyMeasurable,
    ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,div_eq_inv_mul]
  rw [measureReal_def,hMass']

theorem traceSpectralPointProcessLaw_map_fst_eq
    {W L : ℕ} (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ] (s : ℝ) (z : ℂ) :
    (traceSpectralPointProcessLaw μ s z : Measure (ℂ × PlanarVagueMeasure)).map Prod.fst =
      μ.map standardizedMatrixTrace := by
  let C (A : BandMatrix W L) := PlanarVagueMeasure.ofFinite
    (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z))
  have hC : Measurable C := PlanarVagueMeasure.continuous_ofFinite.measurable.comp
    (measurable_pi_iff.mpr fun j ↦
      (measurable_orderedEigenvalues.eval (a := j)).sub_const z |>.const_mul (s:ℂ))
  change (μ.map (fun A ↦ (standardizedMatrixTrace A,C A))).map Prod.fst = _
  rw [Measure.map_map measurable_fst ((continuous_standardizedMatrixTrace W L).measurable.prodMk hC)]
  rfl

theorem map_standardizedMatrixTrace_of_trace_decomposition {W L : ℕ}
    (hW : 0 < W) (hL : 0 < L) (μ M : Measure (BandMatrix W L)) [IsProbabilityMeasure M]
    (hDec : μ.map (fun A ↦ (matrixMeanTrace A,traceCenteredMatrix A)) =
      (circularGaussian (traceShiftVariance W L)).prod M) :
    μ.map standardizedMatrixTrace = circularGaussian 1 := by
  let U (t : ℂ) := t*(((Real.sqrt (traceShiftVariance W L:ℝ))⁻¹:ℝ):ℂ)
  have hU : Measurable U := measurable_id.mul measurable_const
  have hMean : μ.map matrixMeanTrace = circularGaussian (traceShiftVariance W L) := by
    have hPair := (continuous_matrixMeanTrace W L).measurable.prodMk
      (continuous_traceCenteredMatrix W L).measurable
    rw [← show Prod.fst ∘ (fun A : BandMatrix W L ↦ (matrixMeanTrace A,traceCenteredMatrix A)) =
      matrixMeanTrace from rfl,← Measure.map_map measurable_fst hPair,hDec,
      Measure.map_fst_prod,measure_univ,one_smul]
  change μ.map (U ∘ matrixMeanTrace) = _
  rw [← Measure.map_map hU (continuous_matrixMeanTrace W L).measurable,hMean]
  exact circularGaussian_map_standardize (traceShiftVariance_pos hW hL)

/-- The unfolded spectrum of the original matrix conditioned on its standardized trace. -/
def traceEventSpectralPointProcessLaw {W L : ℕ}
    (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ] (s : ℝ) (z : ℂ) (E : Set ℂ) :
    ProbabilityMeasure PlanarVagueMeasure :=
  conditionedObservationLaw μ (measurable_scaledSpectralConfiguration s z)
    (standardizedMatrixTrace ⁻¹' E)

theorem traceEventSpectralPointProcessLaw_eq_conditionedSnd {W L : ℕ}
    (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ] (s : ℝ) (z : ℂ)
    {E : Set ℂ} (hE : MeasurableSet E) :
    traceEventSpectralPointProcessLaw μ s z E =
      conditionedObservationLaw (traceSpectralPointProcessLaw μ s z : Measure (ℂ × PlanarVagueMeasure))
        measurable_snd (Prod.fst ⁻¹' E) := by
  let T (A : BandMatrix W L) := (standardizedMatrixTrace A,scaledSpectralConfiguration s z A)
  have hT : MeasurePreserving T μ (traceSpectralPointProcessLaw μ s z : Measure (ℂ × PlanarVagueMeasure)) :=
    ⟨(continuous_standardizedMatrixTrace W L).measurable.prodMk
      (measurable_scaledSpectralConfiguration s z),rfl⟩
  exact conditionedObservationLaw_comp_of_measurePreserving hT measurable_snd (measurable_fst hE)

def BulkPoissonTraceEventLimit (ν : ℕ → ℂ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ (W L : ℕ → ℕ) (z : ℕ → ℂ),
    (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) → (∀ n, z n ∈ bulk δ) →
    Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ E : Set ℂ, MeasurableSet E → circularGaussian 1 E ≠ 0 →
    Tendsto (fun n ↦ traceEventSpectralPointProcessLaw (matrixLaw (W n) (L n))
      (Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) (z n))) (z n) E) atTop (𝓝 unitPlanarPoissonLaw) ∧
    Tendsto (fun n ↦ traceEventSpectralPointProcessLaw (openMatrixLaw (W n) (L n))
      (Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) (z n))) (z n) E) atTop (𝓝 unitPlanarPoissonLaw)

set_option maxHeartbeats 4000000 in
theorem bulkPoissonTraceEventLimit_of_traceIndependence {ν : ℕ → ℂ → ℝ}
    (h : BulkPoissonTraceIndependence ν) : BulkPoissonTraceEventLimit ν := by
  intro δ hδ hδ' W L z hW hL hz hN hScale E hE hMass
  let s (n : ℕ) := Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) (z n))
  have hL' (n : ℕ) : 0 < L n := by have := hL n; omega
  obtain ⟨hRing,hOpen⟩ := h δ hδ hδ' W L z hW hL hz hN hScale
  constructor
  · refine (tendsto_conditionedSnd_of_fixed_first_marginal (circularGaussianProbability 1)
      unitPlanarPoissonLaw ?_ hRing hE hMass).congr fun n ↦
        (traceEventSpectralPointProcessLaw_eq_conditionedSnd _ (s n) (z n) hE).symm
    intro n
    rw [traceSpectralPointProcessLaw_map_fst_eq]
    exact map_standardizedMatrixTrace_of_trace_decomposition (hW n) (hL' n) _ _
      (matrixLaw_map_meanTrace_traceCenteredMatrix (hW n) (hL' n))
  · refine (tendsto_conditionedSnd_of_fixed_first_marginal (circularGaussianProbability 1)
      unitPlanarPoissonLaw ?_ hOpen hE hMass).congr fun n ↦
        (traceEventSpectralPointProcessLaw_eq_conditionedSnd _ (s n) (z n) hE).symm
    intro n
    rw [traceSpectralPointProcessLaw_map_fst_eq]
    exact map_standardizedMatrixTrace_of_trace_decomposition (hW n) (hL' n) _ _
      (openMatrixLaw_map_meanTrace_traceCenteredMatrix (hW n) (hL' n))

theorem bulkPoissonTraceEventLimit_of_theorem1_4 (h : Theorem1_4) :
    ∃ ν, IsBulkMeanDensity ν ∧ BulkPoissonTraceEventLimit ν := by
  obtain ⟨ν,hν,hT⟩ := bulkPoissonTraceIndependence_of_theorem1_4 h
  exact ⟨ν,hν,bulkPoissonTraceEventLimit_of_traceIndependence hT⟩

end NHBandPoisson
