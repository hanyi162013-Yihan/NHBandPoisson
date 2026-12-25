module

public import NHBandPoisson.CrossoverCholeskyEndpointReadout
public import NHBandPoisson.CrossoverCholeskyEndpointWeakContinuity

/-! The full endpoint density has strictly positive mass and its
normalization defines a continuous family of pinned path laws. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "E[" k "]" => EuclideanSpace ℝ (Fin k×Fin 2)
local notation "Y[" k "]" => crossoverCholeskyEndpointSpace k

private theorem lintegral_pos_of_everywhere_pos {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (hμ : 0<μ univ) {f : X→ℝ≥0∞} (hf : Measurable f) (h : ∀ x,0<f x) :
    0<∫⁻ x,f x ∂μ := by
  rw [lintegral_pos_iff_support hf,show Function.support f=univ from eq_univ_of_forall (fun x ↦ (h x).ne')]
  exact hμ

private theorem crossoverCholeskyDiagonalEndpointDensityKernel_mass_pos {T : ℝ} (hT : 0<T)
    (v y : ℝ) : 0<crossoverCholeskyDiagonalEndpointDensityKernel T v y univ := by
  have hVar : (T/4).toNNReal≠0 := by positivity
  rw [crossoverCholeskyDiagonalEndpointDensityKernel_apply,Measure.smul_apply,smul_eq_mul,
    measure_univ,mul_one,gaussianPDF,ENNReal.ofReal_pos]
  exact gaussianPDFReal_pos _ _ _ hVar

private theorem crossoverCholeskyJointEndpointRowKernel_mass_pos (k : ℕ) (hk : 0<k)
    {T : ℝ} (hT : 0<T) (v : ℝ) (x : X[k]) (y : ℝ) (z : E[k]) :
    0<crossoverCholeskyJointEndpointRowKernel k hk hT v ((x,y),z) univ := by
  let K (b : P) := crossoverCholeskyRowEndpointDensityKernel k hk hT ((x,b),z)
  have hK : Measurable K := (crossoverCholeskyRowEndpointDensityKernel k hk hT).measurable.comp
    ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  rw [crossoverCholeskyJointEndpointRowKernel_apply]
  change 0<(crossoverCholeskyDiagonalEndpointDensityKernel T v y).bind K univ
  rw [Measure.bind_apply MeasurableSet.univ hK.aemeasurable]
  apply lintegral_pos_of_everywhere_pos _ (crossoverCholeskyDiagonalEndpointDensityKernel_mass_pos hT v y)
    ((Measure.measurable_coe MeasurableSet.univ).comp hK)
  intro b
  change 0<crossoverCholeskyRowEndpointDensityKernel k hk hT ((x,b),z) univ
  rw [crossoverCholeskyRowEndpointDensityKernel_apply,Measure.smul_apply,smul_eq_mul,
    measure_univ,mul_one,ENNReal.ofReal_pos]
  have hDet := ((crossoverFreeCholeskyShearFiber_endpointCovariance k hk hT).2 (x,b)).det_pos
  unfold crossoverCholeskyRowEndpointDensity crossoverShearEndpointDensity
  positivity

theorem crossoverCholeskyEndpointDensityKernel_mass_pos {T : ℝ} (hT : 0<T) (v : ℕ→ℝ)
    (k : ℕ) (p : Y[k]) : 0<crossoverCholeskyEndpointDensityKernel hT v k p univ := by
  induction k with
  | zero =>
    let F (b : P) := (crossoverRankOneLogVector b,crossoverRankOnePositivePath b)
    have hF := (continuous_crossoverRankOneLogVector.prodMk continuous_crossoverRankOnePositivePath).measurable
    change 0<((crossoverCholeskyDiagonalEndpointDensityKernel T (v 0)).map F) p univ
    rw [Kernel.map_apply _ hF,Measure.map_apply hF MeasurableSet.univ,preimage_univ]
    exact crossoverCholeskyDiagonalEndpointDensityKernel_mass_pos hT (v 0) p
  | succ k ih =>
    let K (x : X[k+1]) := crossoverCholeskyJointEndpointRowKernel (k+1) (Nat.succ_pos k) hT (v (k+1))
      ((x,p.2.1),p.2.2)
    have hK : Measurable K := (crossoverCholeskyJointEndpointRowKernel _ _ hT _).measurable.comp
      ((measurable_id.prodMk measurable_const).prodMk measurable_const)
    rw [crossoverCholeskyEndpointDensityKernel_succ_apply]
    change 0<(crossoverCholeskyEndpointDensityKernel hT v k p.1).bind K univ
    rw [Measure.bind_apply MeasurableSet.univ hK.aemeasurable]
    exact lintegral_pos_of_everywhere_pos _ (ih p.1) ((Measure.measurable_coe MeasurableSet.univ).comp hK)
      (fun x ↦ crossoverCholeskyJointEndpointRowKernel_mass_pos (k+1) (Nat.succ_pos k) hT (v (k+1)) x p.2.1 p.2.2)

def crossoverCholeskyEndpointBridge {T : ℝ} (hT : 0<T) (v : ℕ→ℝ) (k : ℕ) (p : Y[k]) :
    ProbabilityMeasure X[k+1] :=
  (crossoverCholeskyEndpointFiniteMeasure hT v k p).normalize

private theorem crossoverCholeskyEndpointFiniteMeasure_ne_zero {T : ℝ} (hT : 0<T) (v : ℕ→ℝ)
    (k : ℕ) (p : Y[k]) : crossoverCholeskyEndpointFiniteMeasure hT v k p≠0 := by
  intro h
  have H := congrArg (fun m : FiniteMeasure X[k+1] ↦ (m:Measure X[k+1]) univ) h
  have hPos := crossoverCholeskyEndpointDensityKernel_mass_pos hT v k p
  change crossoverCholeskyEndpointDensityKernel hT v k p univ=(0:Measure X[k+1]) univ at H
  exact hPos.ne' (by simpa using H)

theorem continuous_crossoverCholeskyEndpointBridge {T : ℝ} (hT : 0<T) (v : ℕ→ℝ) (k : ℕ) :
    Continuous (crossoverCholeskyEndpointBridge hT v k) := by
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  exact FiniteMeasure.tendsto_normalize_of_tendsto
    ((continuous_crossoverCholeskyEndpointFiniteMeasure hT v k).tendsto p)
    (crossoverCholeskyEndpointFiniteMeasure_ne_zero hT v k p)

theorem ae_crossoverCholeskyEndpointBridge_terminal {T : ℝ} (hT : 0<T) (v : ℕ→ℝ) (k : ℕ) (p : Y[k]) :
    ∀ᵐ x ∂(crossoverCholeskyEndpointBridge hT v k p:Measure X[k+1]),
      crossoverCholeskyTerminalState (k+1) x=crossoverCholeskyStateFromEndpoints k p := by
  unfold crossoverCholeskyEndpointBridge
  rw [FiniteMeasure.toMeasure_normalize_eq_of_nonzero _ (crossoverCholeskyEndpointFiniteMeasure_ne_zero hT v k p)]
  apply Measure.ae_smul_measure
  exact ae_crossoverCholeskyEndpointDensityKernel_terminal hT v k p

end NHBandPoisson
