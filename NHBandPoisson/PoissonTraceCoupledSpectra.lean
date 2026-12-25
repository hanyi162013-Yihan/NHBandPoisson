module

public import NHBandPoisson.PoissonTraceIndependence
public import NHBandPoisson.ProbabilityMeasureMapFamily

/-! The original and trace-centered spectra have a joint limit with
the actual standardized trace. Their two limit configurations differ
by the translation specified by that trace. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory
open scoped Topology Matrix

namespace NHBandPoisson

def traceCenteredSpectrumReadout (r : ℝ) (p : ℂ × PlanarVagueMeasure) :
    ℂ × PlanarVagueMeasure × PlanarVagueMeasure :=
  (p.1,p.2,PlanarVagueMeasure.translate ((r:ℂ)*p.1) p.2)

theorem continuous_traceCenteredSpectrumReadout :
    Continuous (fun p : ℝ × (ℂ × PlanarVagueMeasure) ↦ traceCenteredSpectrumReadout p.1 p.2) :=
  continuous_snd.fst.prodMk (continuous_snd.snd.prodMk
    (PlanarVagueMeasure.continuous_translate_joint.comp (continuous_snd.snd.prodMk
      ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd.fst))))

def traceCoupledSpectralPointProcessLaw {W L : ℕ} (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ]
    (s : ℝ) (z : ℂ) : ProbabilityMeasure (ℂ × PlanarVagueMeasure × PlanarVagueMeasure) :=
  (traceSpectralPointProcessLaw μ s z).map
    (traceCenteredSpectrumReadout (s*Real.sqrt (traceShiftVariance W L:ℝ)))

theorem traceCoupledSpectralPointProcessLaw_toMeasure {W L : ℕ} (hW : 0 < W) (hL : 0 < L)
    (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ] (s : ℝ) (z : ℂ) :
    (traceCoupledSpectralPointProcessLaw μ s z : Measure (ℂ × PlanarVagueMeasure × PlanarVagueMeasure)) =
      μ.map (fun A ↦ (standardizedMatrixTrace A,
        PlanarVagueMeasure.ofFinite (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)),
        PlanarVagueMeasure.ofFinite (fun j ↦ (s:ℂ)*(orderedEigenvalues (traceCenteredMatrix A) j-z)))) := by
  let C (A : BandMatrix W L) := PlanarVagueMeasure.ofFinite
    (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z))
  let c := Real.sqrt (traceShiftVariance W L:ℝ)
  have hc : c ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast traceShiftVariance_pos hW hL)).ne'
  have hC : Measurable C := PlanarVagueMeasure.continuous_ofFinite.measurable.comp
    (measurable_pi_iff.mpr fun j ↦
      (measurable_orderedEigenvalues.eval (a := j)).sub_const z |>.const_mul (s:ℂ))
  have hF : Continuous (traceCenteredSpectrumReadout (s*c)) :=
    continuous_traceCenteredSpectrumReadout.comp (continuous_const.prodMk continuous_id)
  change (μ.map (fun A ↦ (standardizedMatrixTrace A,C A))).map (traceCenteredSpectrumReadout (s*c)) =
    μ.map (fun A ↦ (standardizedMatrixTrace A,C A,C (traceCenteredMatrix A)))
  rw [Measure.map_map hF.measurable ((continuous_standardizedMatrixTrace W L).measurable.prodMk hC)]
  congr 1
  funext A
  have hScale : (↑(s*c):ℂ)*standardizedMatrixTrace A = (s:ℂ)*matrixMeanTrace A := by
    change (↑(s*c):ℂ)*(matrixMeanTrace A*((c⁻¹:ℝ):ℂ)) = (s:ℂ)*matrixMeanTrace A
    rw [Complex.ofReal_mul,Complex.ofReal_inv]
    field_simp [show (c:ℂ) ≠ 0 by exact_mod_cast hc]
  have hA : addScalarMatrix (matrixMeanTrace A,traceCenteredMatrix A) = A := by
    simp [addScalarMatrix,traceCenteredMatrix]
  have hShift : PlanarVagueMeasure.translate ((s:ℂ)*matrixMeanTrace A)
      (C (addScalarMatrix (matrixMeanTrace A,traceCenteredMatrix A))) = C (traceCenteredMatrix A) :=
    translate_scaledSpectralConfiguration_addScalar s z (matrixMeanTrace A) (traceCenteredMatrix A)
  rw [hA] at hShift
  change (standardizedMatrixTrace A,C A,PlanarVagueMeasure.translate _ (C A)) =
    (standardizedMatrixTrace A,C A,C (traceCenteredMatrix A))
  rw [hScale,hShift]

def poissonTraceCoupledLimitLaw (r : ℝ) :
    ProbabilityMeasure (ℂ × PlanarVagueMeasure × PlanarVagueMeasure) :=
  ((circularGaussianProbability 1).prod unitPlanarPoissonLaw).map (traceCenteredSpectrumReadout r)

set_option maxHeartbeats 1700000 in
theorem tendsto_traceCoupledSpectralPointProcessLaw
    (W L : ℕ → ℕ) (M : ∀ n, Measure (BandMatrix (W n) (L n))) [∀ n, IsProbabilityMeasure (M n)]
    (s : ℕ → ℝ) (z : ℕ → ℂ) {r : ℝ}
    (hR : Tendsto (fun n ↦ s n*Real.sqrt (traceShiftVariance (W n) (L n):ℝ)) atTop (𝓝 r))
    (h : Tendsto (fun n ↦ traceSpectralPointProcessLaw (M n) (s n) (z n)) atTop
      (𝓝 ((circularGaussianProbability 1).prod unitPlanarPoissonLaw))) :
    Tendsto (fun n ↦ traceCoupledSpectralPointProcessLaw (M n) (s n) (z n))
      atTop (𝓝 (poissonTraceCoupledLimitLaw r)) := by
  let T (q : ℝ × ProbabilityMeasure (ℂ × PlanarVagueMeasure)) := q.2.map (traceCenteredSpectrumReadout q.1)
  have hT : Continuous T := continuous_probabilityMeasure_map_family continuous_traceCenteredSpectrumReadout
  exact (hT.tendsto (r,(circularGaussianProbability 1).prod unitPlanarPoissonLaw)).comp (hR.prodMk_nhds h)

def unfoldedTraceScale (ν : ℕ → ℂ → ℝ) (W L : ℕ) (z : ℂ) : ℝ :=
  Real.sqrt (((W*L:ℕ):ℝ)*ν W z)*Real.sqrt (traceShiftVariance W L:ℝ)

theorem unfoldedTraceScale_eq (ν : ℕ → ℂ → ℝ) {W L : ℕ} {z : ℂ}
    (hW : 0 < W) (hL : 0 < L) (hν : 0 ≤ ν W z) :
    unfoldedTraceScale ν W L z = Real.sqrt (ν W z/(6*(W:ℝ))) := by
  rw [← unfoldedTraceShiftVariance_eq _ hν hW hL, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (Real.sqrt_nonneg _)]
  rfl

theorem tendsto_unfoldedTraceScale_zero
    {ν : ℕ → ℂ → ℝ} (hν : IsBulkMeanDensity ν) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (z : ℕ → ℂ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hz : ∀ n, z n ∈ bulk δ) (hWidth : Tendsto W atTop atTop)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ unfoldedTraceScale ν (W n) (L n) (z n)) atTop (𝓝 0) := by
  have hV := (tendsto_unfoldedTraceShiftVariance_zero hν hδ hδ' W L z hW hL hz hWidth hN hScale).sqrt
  rw [Real.sqrt_zero] at hV
  refine hV.congr fun n ↦ ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg _)]
  rfl

theorem tendsto_unfoldedTraceScale_of_fixedWidth
    {ν : ℕ → ℂ → ℝ} (hν : IsBulkMeanDensity ν) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    {W : ℕ} (hW : 0 < W) (L : ℕ → ℕ) (hL : ∀ n, 0 < L n)
    {z : ℕ → ℂ} {z₀ : ℂ} (hz : ∀ n, z n ∈ bulk δ) (hz₀ : z₀ ∈ bulk δ)
    (hZ : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun n ↦ unfoldedTraceScale ν W (L n) (z n)) atTop
      (𝓝 (Real.sqrt (ν W z₀/(6*(W:ℝ))))) := by
  have hνC : ContinuousOn (ν W) (bulk δ) := by
    apply (hν W hW δ hδ hδ').continuousOn
    exact (eventually_gt_atTop (0:ℕ)).frequently.mono fun _ hl ↦
      (continuous_finiteRingDensity_toReal hW hl).continuousOn
  have hD : Tendsto (fun n ↦ ν W (z n)) atTop (𝓝 (ν W z₀)) :=
    (hνC z₀ hz₀).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hZ,Eventually.of_forall hz⟩)
  refine ((hD.div_const (6*(W:ℝ))).sqrt).congr fun n ↦ ?_
  symm
  apply unfoldedTraceScale_eq ν hW (hL n)
  exact ge_of_tendsto ((hν W hW δ hδ hδ').tendsto_at (hz n))
    (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)

end NHBandPoisson

