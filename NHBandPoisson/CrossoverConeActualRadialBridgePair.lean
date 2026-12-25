module

public import NHBandPoisson.CrossoverConeRadialBridgeKernel
public import NHBandPoisson.CrossoverConeActualBridgePairKernel

/-! The radial projections of the actual pinned bridge are the
analytic chamber heat bridge entrance and its finite-time transitions. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.Elementwise ProbabilityTheory

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "V[" k "]" => Fin k → ℝ
local notation "Y[" k "]" => CrossoverWeylChamber k
local notation "Q[" k "]" => C(unitInterval,M[k])

def crossoverConeWeylChamberBridgeEntrance (k : ℕ) {S : ℝ} (hS : 0<S) (R : ℝ) : Measure Y[k+1] :=
  (crossoverConeIdentityWeylChamberLaw (k := k+1) hS : Measure Y[k+1]).withDensity (fun y ↦
    crossoverConeRadialReturnHeatDensity R y.val / crossoverConeRadialReturnHeatDensity (S+R) (0:V[k+1]))

set_option maxHeartbeats 1500000 in
theorem map_crossoverConeHeatBridgeKernel_identity_positiveChamberReadout {S R : ℝ}
    (hS : 0<S) (hR : 0<R) (k : ℕ) :
    let I := crossoverConeDiagonalState (0:V[k+1])
    (crossoverConeHeatBridgeKernel k S R I I).map (crossoverConePositiveChamberReadout k) =
      crossoverConeWeylChamberBridgeEntrance k hS R := by
  intro I
  let A := crossoverConePositiveChamberReadout k
  let μ := crossoverFreeWeylConeKernel S k I
  let w (Q : P[k+1]) := crossoverConeHeatTransitionDensity k R Q I.val /
    crossoverConeHeatTransitionDensity k (S+R) I I.val
  let f (z : Y[k+1]) := crossoverConeRadialReturnHeatDensity R z.val /
    crossoverConeRadialReturnHeatDensity (S+R) (0:V[k+1])
  have hA : Measurable A := measurable_crossoverConePositiveChamberReadout k
  have hf : Measurable f := ((measurable_crossoverConeRadialReturnHeatDensity (k+1) R).comp
    measurable_subtype_coe).div measurable_const
  have hI : I.val = 1 := by
    unfold I crossoverConeDiagonalState
    simp only [Pi.zero_apply,Real.exp_zero,Complex.ofReal_one,Matrix.diagonal_one]
  have hDen : crossoverConeHeatTransitionDensity k (S+R) I I.val =
      crossoverConeRadialReturnHeatDensity (S+R) (0:V[k+1]) := by
    rw [hI,crossoverConeRadialReturnHeatDensity_zero]
    exact crossoverConeHeatTransitionDensity_identity k (S+R) 1
  have hW : w =ᵐ[μ] fun Q ↦ f (A Q) := by
    filter_upwards [ae_crossoverFreeWeylConeKernel_strictLogSpectrum hS k I] with Q hQ
    unfold w f
    rw [hDen,hI,crossoverConeHeatTransitionDensity_to_identity_eq_radial hR k Q hQ]
    rfl
  rw [crossoverConeHeatBridgeKernel_apply]
  change (μ.withDensity w).map A = _
  rw [withDensity_congr_ae hW,map_withDensity_comp_measurable μ hA hf,
    map_crossoverFreeWeylConeKernel_positiveChamberReadout,
    crossoverFreeWeylConeChamberKernel_identity_eq_heat hS k]
  rfl

theorem isProbabilityMeasure_crossoverConeWeylChamberBridgeEntrance {S R : ℝ}
    (hS : 0<S) (hR : 0<R) (k : ℕ) :
    IsProbabilityMeasure (crossoverConeWeylChamberBridgeEntrance k hS R) := by
  let I := crossoverConeDiagonalState (0:V[k+1])
  have hMarkov := isMarkovKernel_crossoverConeHeatBridgeKernel hS hR k I
  rw [← map_crossoverConeHeatBridgeKernel_identity_positiveChamberReadout hS hR k]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_crossoverConePositiveChamberReadout k).aemeasurable).mpr inferInstance

theorem map_crossoverPinnedWeylConeBridgeLaw_radial_at_time
    {T : ℝ} (hT : 0<T) (k : ℕ) (u : unitInterval) (hu₀ : 0<u) (hu₁ : u<1) :
    let hS : 0 < T*((u:ℝ)-0) := mul_pos hT (sub_pos.mpr hu₀)
    (crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1]).map
      (fun p ↦ crossoverConeChamberReadout (k+1) (p u)) =
      crossoverConeWeylChamberBridgeEntrance k hS (T*(1-(u:ℝ))) := by
  intro hS
  let R := T*(1-(u:ℝ))
  let hR : 0<R := mul_pos hT (sub_pos.mpr hu₁)
  let e : Q[k+1] → M[k+1] := fun p ↦ p u
  have he : Measurable e := (continuous_eval_const u).measurable
  let C := crossoverConeChamberReadout (k+1)
  have hC : Measurable C := measurable_crossoverConeChamberReadout (k+1)
  change Measure.map (C ∘ e) _ = _
  rw [← Measure.map_map hC he,
    map_crossoverPinnedWeylConeBridgeLaw_at_time_heatBridgeKernel hT k u hu₀ hu₁,
    Measure.map_map hC measurable_subtype_coe]
  exact map_crossoverConeHeatBridgeKernel_identity_positiveChamberReadout hS hR k

set_option maxHeartbeats 2300000 in
theorem map_crossoverConeHeatBridgeKernel_compProd_positiveChamberReadout {S R U : ℝ}
    (hS : 0<S) (hR : 0<R) (hU : 0<U) (k : ℕ) :
    let I := crossoverConeDiagonalState (0:V[k+1])
    (crossoverConeHeatBridgeKernel k S (R+U) I I ⊗ₘ crossoverConeHeatBridgeKernel k R U I).map
      (Prod.map (crossoverConePositiveChamberReadout k) (crossoverConePositiveChamberReadout k)) =
      crossoverConeWeylChamberBridgeEntrance k hS (R+U) ⊗ₘ
        crossoverConeWeylChamberBridgeKernel k hR U := by
  intro I
  let μ := crossoverConeHeatBridgeKernel k S (R+U) I I
  let B := crossoverConeHeatBridgeKernel k R U I
  let K := crossoverConeWeylChamberBridgeKernel k hR U
  let C := crossoverConePositiveChamberReadout k
  have hμ := isMarkovKernel_crossoverConeHeatBridgeKernel hS (add_pos hR hU) k I
  have hB : IsMarkovKernel B := isMarkovKernel_crossoverConeHeatBridgeKernel hR hU k I
  have hK : IsMarkovKernel K := isMarkovKernel_crossoverConeWeylChamberBridgeKernel hR hU k
  have hC : Measurable C := measurable_crossoverConePositiveChamberReadout k
  have hMap : μ.map C = crossoverConeWeylChamberBridgeEntrance k hS (R+U) :=
    map_crossoverConeHeatBridgeKernel_identity_positiveChamberReadout hS (add_pos hR hU) k
  have hStrict : ∀ᵐ P ∂μ, StrictMono (crossoverConeSortedLogSpectrum P.val) := by
    unfold μ
    rw [crossoverConeHeatBridgeKernel_apply]
    exact (withDensity_absolutelyContinuous _ _).ae_le
      (ae_crossoverFreeWeylConeKernel_strictLogSpectrum hS k I)
  change (μ ⊗ₘ B).map (Prod.map C C) = crossoverConeWeylChamberBridgeEntrance k hS (R+U) ⊗ₘ K
  rw [← hMap]
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (hC.prodMap hC)]
  change (∫⁻ p, (f ∘ Prod.map C C) p ∂μ ⊗ₘ B) = ∫⁻ p, f p ∂(μ.map C ⊗ₘ K)
  have hProb : IsProbabilityMeasure μ := hμ.isProbabilityMeasure I
  have hMapProb : IsProbabilityMeasure (μ.map C) :=
    (Measure.isProbabilityMeasure_map_iff hC.aemeasurable).mpr hProb
  rw [Measure.lintegral_compProd (hf.comp (hC.prodMap hC)),Measure.lintegral_compProd hf]
  let g (y : Y[k+1]) := ∫⁻ z, f (y,z) ∂K y
  have hg : Measurable g := hf.lintegral_kernel_prod_right'
  change (∫⁻ P, ∫⁻ Q, f (C P,C Q) ∂B P ∂μ) = ∫⁻ y, g y ∂μ.map C
  rw [lintegral_map hg hC]
  apply lintegral_congr_ae
  filter_upwards [hStrict] with P hP
  have hfP : Measurable (fun z ↦ f (C P,z)) := hf.comp (measurable_const.prodMk measurable_id)
  change (∫⁻ Q, f (C P,C Q) ∂B P) = ∫⁻ z, f (C P,z) ∂K (C P)
  rw [← lintegral_map hfP hC,
    map_crossoverConeHeatBridgeKernel_positiveChamberReadout hR hU k P hP]

theorem map_crossoverPinnedWeylConeBridgeLaw_radial_pair_at_times
    {T : ℝ} (hT : 0<T) (k : ℕ) (u w : unitInterval) (hu₀ : 0<u) (huw : u<w) (hw : w<1) :
    let hS : 0 < T*((u:ℝ)-0) := mul_pos hT (sub_pos.mpr hu₀)
    let hR : 0 < T*((w:ℝ)-(u:ℝ)) := mul_pos hT (sub_pos.mpr huw)
    let U := T*(1-(w:ℝ))
    (crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1]).map (fun p ↦
      (crossoverConeChamberReadout (k+1) (p u),crossoverConeChamberReadout (k+1) (p w))) =
      crossoverConeWeylChamberBridgeEntrance k hS (T*((w:ℝ)-(u:ℝ))+U) ⊗ₘ
        crossoverConeWeylChamberBridgeKernel k hR U := by
  intro hS hR U
  let hU : 0<U := mul_pos hT (sub_pos.mpr hw)
  let e : Q[k+1] → M[k+1] × M[k+1] := fun p ↦ (p u,p w)
  have he : Measurable e := (continuous_eval_const u).measurable.prodMk
    (continuous_eval_const w).measurable
  let C := crossoverConeChamberReadout (k+1)
  have hC : Measurable C := measurable_crossoverConeChamberReadout (k+1)
  have hVal : Measurable (Prod.map (Subtype.val : P[k+1] → M[k+1])
      (Subtype.val : P[k+1] → M[k+1])) := measurable_subtype_coe.prodMap measurable_subtype_coe
  change Measure.map (Prod.map C C ∘ e) _ = _
  rw [← Measure.map_map (hC.prodMap hC) he,
    map_crossoverPinnedWeylConeBridgeLaw_pair_at_times_heatBridgeKernel hT k u w hu₀ huw hw,
    Measure.map_map (hC.prodMap hC) hVal]
  exact map_crossoverConeHeatBridgeKernel_compProd_positiveChamberReadout hS hR hU k

end NHBandPoisson
