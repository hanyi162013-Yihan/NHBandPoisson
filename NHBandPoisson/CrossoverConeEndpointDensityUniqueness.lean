module

public import NHBandPoisson.CrossoverConeEndpointChart
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-! Identification of the free terminal law with a continuous
density in the cone chart determines its value at the identity. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise ProbabilityTheory

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "E[" k "]" => EuclideanSpace ℝ (Fin k×Fin 2)
local notation "Y[" k "]" => crossoverCholeskyEndpointSpace k

instance (k : ℕ) : SigmaFinite (crossoverCholeskyEndpointVolume k) := by
  induction k with
  | zero => exact inferInstanceAs (SigmaFinite (volume:Measure ℝ))
  | succ k ih =>
    let := ih
    change SigmaFinite ((crossoverCholeskyEndpointVolume k).prod ((volume:Measure ℝ).prod (volume:Measure E[k+1])))
    infer_instance

instance (k : ℕ) : (crossoverCholeskyEndpointVolume k).IsOpenPosMeasure := by
  induction k with
  | zero => exact inferInstanceAs ((volume:Measure ℝ).IsOpenPosMeasure)
  | succ k ih =>
    let := ih
    change ((crossoverCholeskyEndpointVolume k).prod ((volume:Measure ℝ).prod (volume:Measure E[k+1]))).IsOpenPosMeasure
    infer_instance

theorem continuous_crossoverCholeskyEndpointDensityKernel_mass {T : ℝ} (hT : 0<T) (v : ℕ→ℝ) (k : ℕ) :
    Continuous (fun p : Y[k] ↦ crossoverCholeskyEndpointDensityKernel hT v k p Set.univ) := by
  have h := ENNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp
    (continuous_crossoverCholeskyEndpointFiniteMeasure hT v k))
  exact h.congr (fun _ ↦ FiniteMeasure.ennreal_mass)

theorem crossoverWeylCholeskyEndpointDensityKernel_mass_eq_of_terminal_law
    {T : ℝ} (hT : 0<T) (k : ℕ) (g : Y[k]→ℝ≥0∞) (hg : Continuous g)
    (hLaw :
      (crossoverFreeWeylConePathLaw hT k:Measure C(unitInterval,M[k+1])).map (fun f ↦ f 1)=
        ((crossoverCholeskyEndpointVolume k).withDensity g).map
          (crossoverConeFromCholeskyTerminalState (k+1) ∘ crossoverCholeskyStateFromEndpoints k)) :
    (fun p : Y[k] ↦ crossoverCholeskyEndpointDensityKernel hT (fun i ↦ ((k:ℝ)-2*i)/4) k p Set.univ)=g := by
  let μ := crossoverCholeskyEndpointVolume k
  let v (i : ℕ) := ((k:ℝ)-2*i)/4
  let f (p : Y[k]) := crossoverCholeskyEndpointDensityKernel hT v k p Set.univ
  have hf : Continuous f := continuous_crossoverCholeskyEndpointDensityKernel_mass hT v k
  have hD : μ.withDensity f=μ.withDensity g :=
    (measurableEmbedding_crossoverConeFromCholeskyEndpoints k).map_injective
      ((map_crossoverFreeWeylConePathLaw_terminal_density hT k).symm.trans hLaw)
  have hAe : f=ᵐ[μ] g := (Measure.rnDeriv_withDensity μ hf.measurable).symm.trans
    ((hD.symm ▸ Measure.rnDeriv_withDensity μ hg.measurable) : ((μ.withDensity f).rnDeriv μ)=ᵐ[μ] g)
  exact (Continuous.ae_eq_iff_eq μ hf hg).mp hAe

theorem crossoverWeightedCholeskyState_mass_one_of_continuous_terminal_density
    {T : ℝ} (hT : 0<T) (k : ℕ) (g : Y[k]→ℝ≥0∞) (hg : Continuous g)
    (hLaw :
      (crossoverFreeWeylConePathLaw hT k:Measure C(unitInterval,M[k+1])).map (fun f ↦ f 1)=
        ((crossoverCholeskyEndpointVolume k).withDensity g).map
          (crossoverConeFromCholeskyTerminalState (k+1) ∘ crossoverCholeskyStateFromEndpoints k))
    (hAtZero : let r := k+1
      (g (crossoverCholeskyEndpointZero k)).toReal/(2:ℝ)^(r+ginibreTriangularDimension r) =
        crossoverConeContinuousRadialHeatKernel T (0:Fin r→ℝ) 0/crossoverConeRadialVolumeScale r) :
    crossoverWeightedCholeskyState hT k Set.univ=1 := by
  apply (crossoverCholeskySequentialReturn_eq_heatReturn_iff_mass_one hT k).mp
  rw [← crossoverWeylCholeskyEndpointDensityKernel_zero_mass hT k]
  rw [congrFun (crossoverWeylCholeskyEndpointDensityKernel_mass_eq_of_terminal_law hT k g hg hLaw)
    (crossoverCholeskyEndpointZero k)]
  exact hAtZero

end NHBandPoisson
