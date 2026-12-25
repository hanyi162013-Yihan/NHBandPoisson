module

public import NHBandPoisson.CrossoverPinnedCholeskyRowKernel
public import Mathlib.Probability.Kernel.WithDensity

/-! The pinned row receives its relative Gaussian return density.
This weighted kernel is equivariant under a common shift of the
log diagonal histories. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "E[" k "]" => EuclideanSpace ℝ (Fin k×Fin 2)
local notation "R[" k "]" => Matrix (Fin k×Fin 2) (Fin k×Fin 2) ℝ
local notation "Z[" k "]" => (X[k]×P)

def crossoverCholeskyRowReturnWeight (k : ℕ) {T : ℝ} (hT : 0<T) (x : Z[k]) : ℝ :=
  crossoverGaussianReturnDensityRatio ((T/2) • (1:R[k]))
    (crossoverMatrixRowEndpointCrossMoment (crossoverFreeCholeskyShearFiber k hT x) 1)

theorem continuous_crossoverCholeskyRowReturnWeight (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T) :
    Continuous (crossoverCholeskyRowReturnWeight k hT) := by
  obtain ⟨hC,hDef⟩ := crossoverFreeCholeskyShearFiber_endpointCovariance k hk hT
  have hEnd : Continuous (fun x : Z[k] ↦
      crossoverMatrixRowEndpointCrossMoment (crossoverFreeCholeskyShearFiber k hT x) 1) :=
    (continuous_eval_const (1:unitInterval)).comp hC
  apply continuous_iff_continuousAt.mpr
  intro x
  exact tendsto_crossoverGaussianReturnDensityRatio tendsto_const_nhds hEnd.continuousAt (hDef x).det_pos.ne'

theorem crossoverCholeskyRowReturnWeight_commonScale {k : ℕ} {T : ℝ} (hT : 0<T)
    (s v : P) (x : X[k]) :
    crossoverCholeskyRowReturnWeight k hT (crossoverCholeskyPathScale s x,s+v)=
      crossoverCholeskyRowReturnWeight k hT (x,v) := by
  unfold crossoverCholeskyRowReturnWeight
  rw [crossoverFreeCholeskyShearFiber_commonScale]

def crossoverWeightedCholeskyRowKernel (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T) :
    Kernel Z[k] X[k+1] :=
  ((crossoverPinnedCholeskyRowKernel k hk hT).comap (fun x : Z[k] ↦ (x,(0:E[k])))
    (measurable_id.prodMk measurable_const)).withDensity
      (fun x _ ↦ ENNReal.ofReal (crossoverCholeskyRowReturnWeight k hT x))

instance crossoverWeightedCholeskyRowKernel_isSFiniteKernel (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T) :
    IsSFiniteKernel (crossoverWeightedCholeskyRowKernel k hk hT) :=
  Kernel.IsSFiniteKernel.withDensity _ fun _ _ ↦ ENNReal.ofReal_ne_top

theorem crossoverWeightedCholeskyRowKernel_apply (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T) (x : Z[k]) :
    crossoverWeightedCholeskyRowKernel k hk hT x=
      ENNReal.ofReal (crossoverCholeskyRowReturnWeight k hT x) •
        crossoverPinnedCholeskyRowKernel k hk hT (x,(0:E[k])) := by
  have hW : Measurable (fun x : Z[k]×X[k+1] ↦ ENNReal.ofReal (crossoverCholeskyRowReturnWeight k hT x.1)) :=
    (continuous_crossoverCholeskyRowReturnWeight k hk hT).measurable.ennreal_ofReal.comp measurable_fst
  unfold crossoverWeightedCholeskyRowKernel
  rw [Kernel.withDensity_apply _ hW,withDensity_const,Kernel.comap_apply]

theorem crossoverWeightedCholeskyRowKernel_commonScale {k : ℕ} (hk : 0<k) {T : ℝ} (hT : 0<T)
    (s v : P) (x : X[k]) :
    crossoverWeightedCholeskyRowKernel k hk hT (crossoverCholeskyPathScale s x,s+v)=
      (crossoverWeightedCholeskyRowKernel k hk hT (x,v)).map (crossoverCholeskyPathScale s) := by
  rw [crossoverWeightedCholeskyRowKernel_apply,crossoverWeightedCholeskyRowKernel_apply,
    crossoverCholeskyRowReturnWeight_commonScale,
    Measure.map_smul _ (continuous_crossoverCholeskyPathScale s).measurable.aemeasurable,
    crossoverPinnedCholeskyRowKernel_apply,crossoverPinnedCholeskyRowKernel_apply]
  congr 1
  simpa only [ProbabilityMeasure.toMeasure_map] using congrArg
    (fun m : ProbabilityMeasure X[k+1] ↦ (m:Measure X[k+1]))
    (map_crossoverPinnedCholeskyRow_commonScale hT s v x)

end NHBandPoisson
