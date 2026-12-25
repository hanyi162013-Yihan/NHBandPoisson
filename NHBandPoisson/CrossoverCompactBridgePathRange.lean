module

public import NHBandPoisson.CrossoverCompactBridgeInterpolatedPath
public import NHBandPoisson.GinibreOrbitalDiagonal

/-! Compact bridge polygonal paths have a common compact range in
the ambient Hilbert–Schmidt space. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Metric Set
open scoped BigOperators

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "E[" k "]" => EuclideanSpace ℂ (Fin k×Fin k)

theorem norm_crossoverCompactUnitaryEmbedding (k : ℕ) (u : G[k]) :
    ‖crossoverCompactUnitaryEmbedding u‖=Real.sqrt k := by
  rw [crossoverCompactUnitaryEmbedding,PiLp.norm_eq_of_L2]
  change Real.sqrt (∑ p : Fin k×Fin k,‖u.val p.1 p.2‖^2)=_
  rw [← Finset.univ_product_univ,Finset.sum_product]
  simp only [sum_norm_sq_ginibreUnitary_row,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one]

set_option maxHeartbeats 3700000 in
theorem norm_crossoverCompactBridgeInterpolatedPath_le {k l : ℕ} (x : Fin (l+1)→G[k])
    (t : unitInterval) :
    ‖crossoverCompactBridgeInterpolatedPath l x t‖≤Real.sqrt k := by
  let j := crossoverLatticeCell l t
  let Z := crossoverCompactBridgeGrid l x
  let a := (l+1:ℝ)*(t:ℝ)-(j.val:ℝ)
  have h := (crossoverLatticeCell_bounds l t).2
  have ha₀ : 0≤a := sub_nonneg.mpr h.1
  have ha₁ : a≤1 := by unfold a; linarith only [h.2]
  have hZ (i : Fin (l+2)) : ‖Z i‖=Real.sqrt k := norm_crossoverCompactUnitaryEmbedding k _
  have ht := crossoverLatticeInterpolatedPath_in_cell l Z j t h.1 h.2
  change ‖crossoverLatticeInterpolatedPath l Z t‖≤_
  rw [ht]
  calc
    _ ≤ ‖(1-a) • Z j.castSucc‖+‖a • Z j.succ‖ := norm_add_le _ _
    _ = _ := by
      rw [norm_smul,norm_smul,hZ,hZ,Real.norm_of_nonneg (sub_nonneg.mpr ha₁),Real.norm_of_nonneg ha₀]
      ring

set_option maxHeartbeats 3800000 in
theorem ae_crossoverCompactBridgeInterpolatedLaw_mem_closedBall {k l : ℕ} {τ : ℝ} (hτ : 0<τ) :
    ∀ᵐ f ∂(crossoverCompactBridgeInterpolatedLaw k l hτ:Measure C(unitInterval,E[k])),
      ∀ t,f t∈closedBall (0:E[k]) (Real.sqrt k) := by
  let μ := ginibreSpectralHeatBridge k τ l
  let g := crossoverCompactBridgeInterpolatedPath (k:=k) l
  let A : Set C(unitInterval,E[k]) := {f | ∀ t,f t∈closedBall (0:E[k]) (Real.sqrt k)}
  have hA : MeasurableSet A := by
    have hClosed : IsClosed A := by
      unfold A
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun t ↦ isClosed_closedBall.preimage (continuous_eval_const t)
    exact hClosed.measurableSet
  change ∀ᵐ f ∂μ.map g,f∈A
  apply (ae_map_iff (measurable_crossoverCompactBridgeInterpolatedPath l).aemeasurable hA).mpr
  exact ae_of_all _ fun x t ↦ mem_closedBall_zero_iff.mpr (norm_crossoverCompactBridgeInterpolatedPath_le x t)

end NHBandPoisson
