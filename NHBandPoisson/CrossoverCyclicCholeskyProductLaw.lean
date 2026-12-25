module

public import NHBandPoisson.CrossoverWeightedCholeskyShapeLaw

/-! The full cyclic Cholesky law is reconstructed from its Brownian
log determinant and its determinant-one path. This yields product
integrals even for functionals which depend on both paths. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory ENNReal

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)

def crossoverCholeskyRestoreDeterminant (k : ℕ) (p : P×X[k]) : X[k] :=
  crossoverCholeskyPathScale ((2*(k:ℝ))⁻¹ • p.1) p.2

theorem continuous_crossoverCholeskyRestoreDeterminant (k : ℕ) :
    Continuous (crossoverCholeskyRestoreDeterminant k) := by
  unfold crossoverCholeskyRestoreDeterminant
  exact (continuous_crossoverCholeskyPathScale_joint k).comp
    ((continuous_fst.const_smul (2*(k:ℝ))⁻¹).prodMk continuous_snd)

theorem crossoverCholeskyRestoreDeterminant_logDet_shape {k : ℕ} (hk : 0<k) (x : X[k]) :
    crossoverCholeskyRestoreDeterminant k
      (crossoverCholeskyLogDetPath k x,crossoverCholeskyDeterminantOneState k x)=x := by
  have hn : (k:ℝ)≠0 := by positivity
  have h : (2*(k:ℝ))⁻¹ • crossoverCholeskyLogDetPath k x=crossoverCholeskyMeanLogPath k x := by
    apply ContinuousMap.ext
    intro t
    change (2*(k:ℝ))⁻¹*(2*(∑ i,x.1 t i))=(∑ i,x.1 t i)/(k:ℝ)
    field_simp
  unfold crossoverCholeskyRestoreDeterminant crossoverCholeskyDeterminantOneState
  rw [h,crossoverCholeskyPathScale_add,add_neg_cancel]
  apply Prod.ext
  · apply ContinuousMap.ext
    intro t
    funext i
    change 0+x.1 t i=x.1 t i
    exact zero_add _
  · apply ContinuousMap.ext
    intro t
    change (Real.exp 0:ℂ) • x.2 t=x.2 t
    rw [Real.exp_zero,Complex.ofReal_one,one_smul]

theorem crossoverWeightedCholeskyState_eq_product_map {T : ℝ} (hT : 0<T) (k : ℕ) :
    let μ := crossoverWeightedCholeskyState hT k
    let ν := μ.map (crossoverCholeskyDeterminantOneState (k+1))
    μ=((crossoverBrownianBridgePathLaw (((k+1:ℕ):ℝ)*T):Measure P).prod ν).map
      (crossoverCholeskyRestoreDeterminant (k+1)) := by
  intro μ ν
  let J (x : X[k+1]) := (crossoverCholeskyLogDetPath (k+1) x,crossoverCholeskyDeterminantOneState (k+1) x)
  let R := crossoverCholeskyRestoreDeterminant (k+1)
  have hJ : Measurable J := (continuous_crossoverCholeskyLogDetPath _).measurable.prodMk
    (continuous_crossoverCholeskyDeterminantOneState _).measurable
  have hR : Measurable R := (continuous_crossoverCholeskyRestoreDeterminant _).measurable
  have hComp : R ∘ J=id :=
    funext (crossoverCholeskyRestoreDeterminant_logDet_shape (Nat.succ_pos k))
  rw [← map_crossoverWeightedCholeskyState_logDet_detOne hT k]
  change μ=(μ.map J).map R
  rw [Measure.map_map hR hJ,hComp,Measure.map_id]

theorem lintegral_crossoverWeightedCholeskyState_product {T : ℝ} (hT : 0<T) (k : ℕ)
    (f : X[k+1]→ℝ≥0∞) (hf : Measurable f) :
    let μ := crossoverWeightedCholeskyState hT k
    let ν := μ.map (crossoverCholeskyDeterminantOneState (k+1))
    (∫⁻ x,f x ∂μ)=
      ∫⁻ x,∫⁻ u,f (crossoverCholeskyRestoreDeterminant (k+1) (u,x))
        ∂(crossoverBrownianBridgePathLaw (((k+1:ℕ):ℝ)*T):Measure P) ∂ν := by
  intro μ ν
  let ρ := (crossoverBrownianBridgePathLaw (((k+1:ℕ):ℝ)*T):Measure P)
  let R := crossoverCholeskyRestoreDeterminant (k+1)
  let : IsProbabilityMeasure ρ := inferInstanceAs
    (IsProbabilityMeasure (crossoverBrownianBridgePathLaw (((k+1:ℕ):ℝ)*T):Measure P))
  let : SFinite μ := by
    change SFinite (crossoverWeightedCholeskyState hT k)
    rw [crossoverWeightedCholeskyState_eq_historyKernel]
    infer_instance
  let : SFinite ν := inferInstanceAs (SFinite (μ.map (crossoverCholeskyDeterminantOneState (k+1))))
  have hR : Measurable R := (continuous_crossoverCholeskyRestoreDeterminant _).measurable
  have hμ : μ=(ρ.prod ν).map R := crossoverWeightedCholeskyState_eq_product_map hT k
  conv_lhs => rw [hμ]
  rw [lintegral_map hf hR]
  exact lintegral_prod_symm (fun p ↦ f (R p)) (hf.comp hR).aemeasurable

end NHBandPoisson
