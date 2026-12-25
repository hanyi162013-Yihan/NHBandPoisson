module

public import NHBandPoisson.CrossoverConeBridgePrefixMarkov
public import NHBandPoisson.CrossoverConeRadialBridgeKernel
public import NHBandPoisson.CrossoverConeBridgeInteriorSupport

/-! At positive interior times, the future ordered log spectrum
conditional on the entire bridge past follows the analytic chamber kernel. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise ProbabilityTheory Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "Q[" k "]" => C(unitInterval,M[k])
local notation "Y[" k "]" => CrossoverWeylChamber k

set_option maxHeartbeats 2600000 in
theorem lintegral_crossoverPinnedWeylConeBridgeLaw_prefix_later_radial
    {T : ℝ} (hT : 0<T) (k : ℕ) (u w : unitInterval)
    (hu₀ : 0<u) (huw : u<w) (hw₁ : w<1) (f : Q[k+1] × Y[k+1] → ℝ≥0∞) (hf : Measurable f) :
    let hR : 0 < T*((w:ℝ)-(u:ℝ)) := mul_pos hT (sub_pos.mpr huw)
    let U := T*(1-(w:ℝ))
    (∫⁻ p, f (crossoverConeAffinePrefix (k+1) u p,crossoverConeChamberReadout (k+1) (p w))
      ∂(crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1])) =
      ∫⁻ p, ∫⁻ y, f (p,y) ∂crossoverConeWeylChamberBridgeKernel k hR U
        (crossoverConeChamberReadout (k+1) (p 1))
        ∂(crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1]).map (crossoverConeAffinePrefix (k+1) u) := by
  intro hR U
  let R := T*((w:ℝ)-(u:ℝ))
  let hU : 0<U := mul_pos hT (sub_pos.mpr hw₁)
  let C := crossoverConeChamberReadout (k+1)
  let A := crossoverConePositiveChamberReadout k
  let G (q : Q[k+1] × M[k+1]) := f (q.1,C q.2)
  let I := crossoverConeDiagonalState (0:Fin (k+1) → ℝ)
  let ρ := (crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1])
  let e := crossoverConeAffinePrefix (k+1) u
  let L (p : Q[k+1]) := crossoverPositiveConeLift (p 1)
  have hC : Measurable C := measurable_crossoverConeChamberReadout (k+1)
  have hA : Measurable A := measurable_crossoverConePositiveChamberReadout k
  have hG : Measurable G := hf.comp (measurable_id.prodMap hC)
  have he : Measurable e := (continuous_crossoverConeAffinePrefix (k+1) u).measurable
  let S := {P : M[k+1] | P.PosDef ∧ StrictMono (crossoverConeSortedLogSpectrum P)}
  have hS : MeasurableSet S := (measurableSet_crossoverPositiveCone (k+1)).inter
    ((measurable_crossoverConeSortedLogSpectrum (k+1)) (measurableSet_crossoverWeylChamber (k+1)))
  have hEnd : ∀ᵐ p ∂ρ.map e, (p 1).PosDef ∧ StrictMono (crossoverConeSortedLogSpectrum (p 1)) := by
    apply (ae_map_iff he.aemeasurable
      (hS.preimage (continuous_eval_const (1:unitInterval)).measurable)).mpr
    exact (ae_crossoverPinnedWeylConeBridgeLaw_at_time_strictLogSpectrum hT k u hu₀ (huw.trans hw₁)).mono
      (fun p hp ↦ by
        rw [crossoverConeAffinePrefix_one]
        exact hp)
  change (∫⁻ p, G (e p,p w) ∂ρ) = _
  rw [lintegral_crossoverPinnedWeylConeBridgeLaw_prefix_later_heatBridgeKernel hT k u w hu₀ huw hw₁ G hG]
  apply lintegral_congr_ae
  filter_upwards [hEnd] with p hp
  have hLp : (L p).val = p 1 := crossoverPositiveConeLift_val hp.1
  have hStrict : StrictMono (crossoverConeSortedLogSpectrum (L p).val) := hLp ▸ hp.2
  have hfP : Measurable (fun y ↦ f (p,y)) := hf.comp (measurable_const.prodMk measurable_id)
  change (∫⁻ X, f (p,A X) ∂crossoverConeHeatBridgeKernel k R U I (L p)) =
    ∫⁻ y, f (p,y) ∂crossoverConeWeylChamberBridgeKernel k hR U (C (p 1))
  rw [← lintegral_map hfP hA,
    map_crossoverConeHeatBridgeKernel_positiveChamberReadout hR hU k (L p) hStrict]
  have hA' : crossoverConePositiveChamberReadout k (L p) = C (p 1) := congrArg C hLp
  rw [hA']

end NHBandPoisson
