module

public import NHBandPoisson.CrossoverCompactBridgePrefixDensity
public import NHBandPoisson.CrossoverCompactBridgeSchedule

/-! The normalized return weight converges uniformly in the endpoint
when its remaining time and total time converge to positive limits. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "P" => Set.Ioi (0:ℝ)

theorem continuous_ginibreUnitaryHeatReal_positiveTime (k : ℕ) :
    Continuous (fun p : P×G[k] ↦ ginibreUnitaryHeatReal k p.1.val p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  exact (continuousAt_ginibreUnitaryHeatReal_joint k (p.1.val,p.2) p.1.property).comp
    (f:=fun p : P×G[k] ↦ (p.1.val,p.2))
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousAt

def crossoverCompactBridgeReturnTest (k : ℕ) (r T : P) : C(G[k],ℂ) :=
  ⟨fun u ↦ ((ginibreUnitaryHeatReal k r.val u⁻¹ / ginibreUnitaryHeatReal k T.val 1:ℝ):ℂ),
    Complex.continuous_ofReal.comp (((continuous_ginibreUnitaryHeatReal_positiveTime k).comp
      (continuous_const.prodMk continuous_inv)).div_const _)⟩

theorem crossoverCompactBridgeReturnTest_eq_density_toReal (k : ℕ) (r T : P) (u : G[k]) :
    crossoverCompactBridgeReturnTest k r T u=(↑(crossoverCompactBridgeReturnDensity k r.val T.val u).toReal:ℂ) := by
  have hT : 0<ginibreUnitaryHeatReal k T.val (1:G[k]) :=
    ENNReal.ofReal_pos.mp (ginibreSpectralHeatKernel_one_pos (k:=k) _ T.property)
  change ((ginibreUnitaryHeatReal k r.val u⁻¹ / ginibreUnitaryHeatReal k T.val 1:ℝ):ℂ)=_
  rw [crossoverCompactBridgeReturnDensity,ENNReal.toReal_mul,ENNReal.toReal_inv]
  unfold ginibreSpectralHeatKernel
  rw [ENNReal.toReal_ofReal hT.le,ENNReal.toReal_ofReal (ginibreUnitaryHeatReal_nonneg _ r.property _),
    div_eq_mul_inv,mul_comm]

theorem continuous_crossoverCompactBridgeReturnTest (k : ℕ) :
    Continuous (fun p : P×P ↦ crossoverCompactBridgeReturnTest k p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (P×P)×G[k] ↦
    ((ginibreUnitaryHeatReal k p.1.1.val p.2⁻¹ / ginibreUnitaryHeatReal k p.1.2.val 1:ℝ):ℂ))
  have hA : Continuous (fun p : (P×P)×G[k] ↦ ginibreUnitaryHeatReal k p.1.1.val p.2⁻¹) :=
    (continuous_ginibreUnitaryHeatReal_positiveTime k).comp
    ((continuous_fst.comp continuous_fst).prodMk (continuous_inv.comp continuous_snd))
  have hB : Continuous (fun p : (P×P)×G[k] ↦ ginibreUnitaryHeatReal k p.1.2.val 1) :=
    (continuous_ginibreUnitaryHeatReal_positiveTime k).comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_const)
  refine Complex.continuous_ofReal.comp (hA.div hB (fun p ↦ ?_))
  exact (ENNReal.ofReal_pos.mp (ginibreSpectralHeatKernel_one_pos (k:=k) _ p.1.2.property)).ne'

end NHBandPoisson
