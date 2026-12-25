module

public import NHBandPoisson.CrossoverCholeskyDiagonalCenter
public import NHBandPoisson.CrossoverCholeskyDriverStart
public import NHBandPoisson.CrossoverRankOnePinnedLatticePalm

/-! Removing the terminal line of each free diagonal path gives the
independent zero-to-zero bridge drivers used for cyclic closure. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "H[" k "]" => (Fin k→P)

theorem ae_crossoverBrownianBridgePathLaw_eval_one {T : ℝ} (hT : 0≤T) :
    ∀ᵐ f ∂(crossoverBrownianBridgePathLaw T:Measure P),f 1=0 := by
  filter_upwards [ae_crossoverBrownianBridgePathLaw_periodic T,
    ae_crossoverBrownianBridgePathLaw_eval_zero hT] with f h₁ h₀
  exact h₁.trans h₀

private theorem map_terminalLine_joint_of_ae_zero (μ : ProbabilityMeasure P) (ν : ProbabilityMeasure ℝ)
    (h : ∀ᵐ f ∂(μ:Measure P),f 1=0) :
    (((μ.prod ν).map openBulkPathFromEndpoint : ProbabilityMeasure P):Measure P).map
      (fun f ↦ (unitIntervalBridge f,f 1))=(μ:Measure P).prod (ν:Measure ℝ) := by
  let G := openBulkPathFromEndpoint
  let R (f : P) := (unitIntervalBridge f,f 1)
  have hR : Measurable R := continuous_unitIntervalBridge.measurable.prodMk
    (continuous_eval_const (1:unitInterval)).measurable
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,
    Measure.map_map hR continuous_openBulkPathFromEndpoint.measurable]
  have hM : MeasurableSet {p : P×ℝ | (R ∘ G) p=id p} :=
    measurableSet_eq_fun (hR.comp continuous_openBulkPathFromEndpoint.measurable) measurable_id
  rw [Measure.map_congr (f:=R ∘ G) (g:=id) ?_,Measure.map_id]
  apply (Measure.ae_prod_iff_ae_ae hM).mpr
  filter_upwards [h] with f hf
  refine ae_of_all _ fun y ↦ Prod.ext ?_ ?_
  · apply ContinuousMap.ext
    intro t
    change unitIntervalBridge (f+y • unitIntervalTime) t=f t
    rw [unitIntervalBridge_apply]
    change f t+y*(t:ℝ)-(t:ℝ)*(f 1+y*(1:ℝ))=f t
    rw [hf]
    ring
  · change f 1+y*(1:ℝ)=y
    simp [hf]

theorem map_crossoverBrownianFreeDriverLaw_bridge_endpoint {T : ℝ} (hT : 0≤T) :
    (crossoverBrownianFreeDriverLaw T:Measure P).map (fun f ↦ (unitIntervalBridge f,f 1))=
      (crossoverBrownianBridgePathLaw T:Measure P).prod (crossoverGaussianEndpointLaw T:Measure ℝ) :=
  map_terminalLine_joint_of_ae_zero _ _ (ae_crossoverBrownianBridgePathLaw_eval_one hT)

theorem map_crossoverCholeskyDiagonalFreePathLaw_bridge_endpoint {T : ℝ} (hT : 0≤T) (v : ℝ) :
    (crossoverCholeskyDiagonalFreePathLaw T v:Measure P).map (fun f ↦ (unitIntervalBridge f,f 1))=
      (crossoverCholeskyDiagonalBridgeLaw T:Measure P).prod
        (crossoverCholeskyDiagonalEndpointLaw T v:Measure ℝ) := by
  rw [crossoverCholeskyDiagonalFreePathLaw_eq_bridge_plus_endpoint hT v]
  apply map_terminalLine_joint_of_ae_zero
  rw [crossoverCholeskyDiagonalBridgeLaw,ProbabilityMeasure.toMeasure_map,
    ae_map_iff (by fun_prop) (measurableSet_eq_fun
      (continuous_eval_const (1:unitInterval)).measurable measurable_const)]
  filter_upwards [ae_crossoverBrownianBridgePathLaw_eval_one hT] with f hf
  change (1/2:ℝ)*f 1=0
  simp [hf]

theorem map_crossoverCholeskyDiagonalFreePathLaw_bridge {T : ℝ} (hT : 0≤T) (v : ℝ) :
    (crossoverCholeskyDiagonalFreePathLaw T v:Measure P).map unitIntervalBridge=
      (crossoverCholeskyDiagonalBridgeLaw T:Measure P) := by
  have h := congrArg (Measure.map Prod.fst) (map_crossoverCholeskyDiagonalFreePathLaw_bridge_endpoint hT v)
  simpa only [Measure.map_map measurable_fst
    (continuous_unitIntervalBridge.measurable.prodMk (continuous_eval_const (1:unitInterval)).measurable),
    Function.comp_def,Measure.map_fst_prod,measure_univ,one_smul] using h

theorem map_crossoverCholeskyDiagonal_product_bridge {T : ℝ} (hT : 0≤T) (k : ℕ) (v : ℕ→ℝ) :
    (Measure.pi (fun i : Fin k ↦ (crossoverCholeskyDiagonalFreePathLaw T (v i.val):Measure P))).map
      (fun p : H[k] ↦ fun i ↦ unitIntervalBridge (p i))=
      Measure.pi (fun _ : Fin k ↦ (crossoverCholeskyDiagonalBridgeLaw T:Measure P)) := by
  rw [Measure.pi_map_pi (fun _ ↦ continuous_unitIntervalBridge.measurable.aemeasurable)]
  simp only [map_crossoverCholeskyDiagonalFreePathLaw_bridge hT]

end NHBandPoisson
