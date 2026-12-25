module

public import NHBandPoisson.CrossoverCholeskyScaleFiber

/-! Common rescaling commutes with the free and endpoint-pinned
row kernels. The pinned return density factor is unchanged. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ (Fin k×Fin 2))

theorem continuous_crossoverCholeskyPathScale {k : ℕ} (s : P) :
    Continuous (crossoverCholeskyPathScale (k:=k) s) := by
  apply Continuous.prodMk
  · apply ContinuousMap.continuous_of_continuous_uncurry
    apply continuous_pi
    intro i
    change Continuous (fun p : X[k]×unitInterval ↦ s p.2+p.1.1 p.2 i)
    exact (s.continuous.comp continuous_snd).add ((continuous_apply i).comp
      (continuous_fst.fst.eval continuous_snd))
  · apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : X[k]×unitInterval ↦ (Real.exp (s p.2):ℂ) • p.1.2 p.2)
    exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (s.continuous.comp continuous_snd))).smul (continuous_fst.snd.eval continuous_snd)

theorem map_crossoverQuadraticStateExtend_commonScale {k : ℕ} (s v : P) (x : X[k])
    (μ : ProbabilityMeasure V[k]) :
    μ.map (fun z ↦ crossoverQuadraticStateExtend k ((crossoverCholeskyPathScale s x,s+v),z))=
      (μ.map (fun z ↦ crossoverQuadraticStateExtend k ((x,v),z))).map
        (crossoverCholeskyPathScale s) := by
  have hE : Measurable (fun z : V[k] ↦ crossoverQuadraticStateExtend k ((x,v),z)) :=
    (continuous_crossoverQuadraticStateExtend k).measurable.comp (measurable_const.prodMk measurable_id)
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (continuous_crossoverCholeskyPathScale s).measurable hE]
  congr 1
  funext z
  exact crossoverQuadraticStateExtend_commonScale s v x z

theorem map_crossoverPinnedCholeskyRow_commonScale {k : ℕ} {T : ℝ} (hT : 0<T)
    (s v : P) (x : X[k]) :
    (crossoverPathTerminalBridgeLaw
      (crossoverFreeCholeskyShearFiber k hT (crossoverCholeskyPathScale s x,s+v)) 0).map
      (fun z ↦ crossoverQuadraticStateExtend k ((crossoverCholeskyPathScale s x,s+v),z))=
      ((crossoverPathTerminalBridgeLaw (crossoverFreeCholeskyShearFiber k hT (x,v)) 0).map
        (fun z ↦ crossoverQuadraticStateExtend k ((x,v),z))).map (crossoverCholeskyPathScale s) := by
  rw [crossoverFreeCholeskyShearFiber_commonScale,map_crossoverQuadraticStateExtend_commonScale]

end NHBandPoisson
