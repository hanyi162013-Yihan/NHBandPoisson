module

public import NHBandPoisson.CrossoverCholeskyRowScale
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The free Cholesky recursion is composition with a Markov kernel
whose input consists of the triangular prefix and the next diagonal. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ (Fin k×Fin 2))
local notation "Z[" k "]" => (X[k]×P)

def crossoverFreeCholeskyShearKernel (k : ℕ) {T : ℝ} (hT : 0<T) : Kernel Z[k] V[k] :=
  ⟨fun x ↦ (crossoverFreeCholeskyShearFiber k hT x:Measure V[k]),by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure BorelSpace.measurable_eq isPiSystem_isOpen
    intro G hG
    apply LowerSemicontinuous.measurable
    rw [lowerSemicontinuous_iff_le_liminf]
    intro x
    exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto
      (continuous_crossoverFreeCholeskyShearFiber k hT).continuousAt hG⟩

instance crossoverFreeCholeskyShearKernel_isMarkovKernel (k : ℕ) {T : ℝ} (hT : 0<T) :
    IsMarkovKernel (crossoverFreeCholeskyShearKernel k hT) where
  isProbabilityMeasure x := by
    change IsProbabilityMeasure (crossoverFreeCholeskyShearFiber k hT x:Measure V[k])
    infer_instance

def crossoverFreeCholeskyRowKernel (k : ℕ) {T : ℝ} (hT : 0<T) : Kernel Z[k] X[k+1] :=
  (Kernel.id ×ₖ crossoverFreeCholeskyShearKernel k hT).map (crossoverQuadraticStateExtend k)

theorem crossoverFreeCholeskyRowKernel_apply (k : ℕ) {T : ℝ} (hT : 0<T) (x : Z[k]) :
    crossoverFreeCholeskyRowKernel k hT x=
      (crossoverFreeCholeskyShearFiber k hT x:Measure V[k]).map (fun z ↦ crossoverQuadraticStateExtend k (x,z)) := by
  have hF := (continuous_crossoverQuadraticStateExtend k).measurable
  have hx : Measurable (Prod.mk x : V[k]→Z[k]×V[k]) := measurable_const.prodMk measurable_id
  unfold crossoverFreeCholeskyRowKernel
  rw [Kernel.map_apply _ hF,Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod,
    Measure.map_map hF hx]
  rfl

instance crossoverFreeCholeskyRowKernel_isMarkovKernel (k : ℕ) {T : ℝ} (hT : 0<T) :
    IsMarkovKernel (crossoverFreeCholeskyRowKernel k hT) where
  isProbabilityMeasure x := by
    rw [crossoverFreeCholeskyRowKernel_apply]
    exact (Measure.isProbabilityMeasure_map_iff
      ((continuous_crossoverQuadraticStateExtend k).measurable.comp
        (measurable_const.prodMk measurable_id)).aemeasurable).mpr inferInstance

theorem crossoverFreeCholeskyRankStep_eq_rowKernel (k : ℕ) {T : ℝ} (hT : 0<T)
    (v : ℝ) (μ : ProbabilityMeasure X[k]) :
    (crossoverFreeCholeskyRankStep k hT v μ:Measure X[k+1])=
      ((μ.prod (crossoverCholeskyDiagonalFreePathLaw T v)):Measure Z[k]).bind
        (crossoverFreeCholeskyRowKernel k hT) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_crossoverFreeCholeskyRankStep k hT v μ f hf,
    Measure.lintegral_bind (crossoverFreeCholeskyRowKernel k hT).measurable.aemeasurable hf.aemeasurable]
  apply lintegral_congr
  intro x
  have hF : Measurable (fun z : V[k] ↦ crossoverQuadraticStateExtend k (x,z)) :=
    (continuous_crossoverQuadraticStateExtend k).measurable.comp (measurable_const.prodMk measurable_id)
  rw [crossoverFreeCholeskyRowKernel_apply,lintegral_map hf hF]

end NHBandPoisson
