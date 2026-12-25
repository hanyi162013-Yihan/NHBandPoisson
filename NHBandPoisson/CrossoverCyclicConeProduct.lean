module

public import NHBandPoisson.CrossoverCyclicCholeskyProductLaw

/-! The cyclic cone law is obtained by multiplying a determinant-one
cone path by the exponentiated scalar Brownian bridge. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "Q[" k "]" => C(unitInterval,M[k])
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)

def crossoverConeRestoreDeterminant (k : ℕ) (p : P×Q[k]) : Q[k] :=
  ⟨fun t ↦ (Real.exp ((k:ℝ)⁻¹*p.1 t):ℂ) • p.2 t,
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (p.1.continuous.const_mul _))).smul p.2.continuous⟩

theorem continuous_crossoverConeRestoreDeterminant (k : ℕ) :
    Continuous (crossoverConeRestoreDeterminant k) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (P×Q[k])×unitInterval ↦
    (Real.exp ((k:ℝ)⁻¹*p.1.1 p.2):ℂ) • p.1.2 p.2)
  exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    ((continuous_fst.fst.eval continuous_snd).const_mul _))).smul (continuous_fst.snd.eval continuous_snd)

theorem crossoverCholeskyConeReadout_restoreDeterminant {k : ℕ} (hk : 0<k) (p : P×X[k]) :
    crossoverCholeskyConeReadout k (crossoverCholeskyRestoreDeterminant k p)=
      crossoverConeRestoreDeterminant k (p.1,crossoverCholeskyConeReadout k p.2) := by
  apply ContinuousMap.ext
  intro t
  unfold crossoverCholeskyRestoreDeterminant
  rw [crossoverCholeskyConeReadout_commonScale]
  change (Real.exp (2*((2*(k:ℝ))⁻¹*p.1 t)):ℂ) • crossoverCholeskyConeReadout k p.2 t=
    (Real.exp ((k:ℝ)⁻¹*p.1 t):ℂ) • crossoverCholeskyConeReadout k p.2 t
  have hn : (k:ℝ)≠0 := by positivity
  congr 3
  field_simp

theorem map_crossoverWeightedCholeskyState_cone_product {T : ℝ} (hT : 0<T) (k : ℕ) :
    let μ := crossoverWeightedCholeskyState hT k
    let F := crossoverCholeskyConeReadout (k+1)
    let D := crossoverCholeskyDeterminantOneState (k+1)
    μ.map F=
      ((crossoverBrownianBridgePathLaw (((k+1:ℕ):ℝ)*T):Measure P).prod
        (μ.map (F ∘ D))).map (crossoverConeRestoreDeterminant (k+1)) := by
  intro μ F D
  let ρ := (crossoverBrownianBridgePathLaw (((k+1:ℕ):ℝ)*T):Measure P)
  let ν := μ.map D
  let R := crossoverCholeskyRestoreDeterminant (k+1)
  let A := crossoverConeRestoreDeterminant (k+1)
  have hF : Measurable F := (continuous_crossoverCholeskyConeReadout _).measurable
  have hD : Measurable D := (continuous_crossoverCholeskyDeterminantOneState _).measurable
  have hR : Measurable R := (continuous_crossoverCholeskyRestoreDeterminant _).measurable
  have hA : Measurable A := (continuous_crossoverConeRestoreDeterminant _).measurable
  let : IsProbabilityMeasure ρ := inferInstanceAs
    (IsProbabilityMeasure (crossoverBrownianBridgePathLaw (((k+1:ℕ):ℝ)*T):Measure P))
  let : SFinite μ := by
    change SFinite (crossoverWeightedCholeskyState hT k)
    rw [crossoverWeightedCholeskyState_eq_historyKernel]
    infer_instance
  let : SFinite ν := inferInstanceAs (SFinite (μ.map D))
  have hμ : μ=(ρ.prod ν).map R := crossoverWeightedCholeskyState_eq_product_map hT k
  conv_lhs => rw [hμ]
  rw [Measure.map_map hF hR,← Measure.map_map hF hD]
  change (ρ.prod ν).map (F ∘ R)=(ρ.prod (ν.map F)).map A
  have hProd : (ρ.prod ν).map (Prod.map id F)=ρ.prod (ν.map F) := by
    rw [← Measure.map_prod_map ρ ν measurable_id hF,Measure.map_id]
  rw [← hProd,Measure.map_map hA (measurable_id.prodMap hF)]
  congr 1
  funext p
  exact crossoverCholeskyConeReadout_restoreDeterminant (Nat.succ_pos k) p

end NHBandPoisson
