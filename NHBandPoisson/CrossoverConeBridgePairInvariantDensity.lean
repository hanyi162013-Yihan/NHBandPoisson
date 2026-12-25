module

public import NHBandPoisson.CrossoverConeActualBridgePairKernel

/-! The invariant cone volume can be regarded as a measure on positive
states. The actual two-time bridge then has a product of three heat densities. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise ProbabilityTheory

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "V[" k "]" => Fin k → ℝ
local notation "Q[" k "]" => C(unitInterval,M[k])

theorem ae_crossoverConeInvariantVolume_posDef (k : ℕ) :
    ∀ᵐ Q ∂crossoverConeInvariantVolume k, Q.PosDef := by
  unfold crossoverConeInvariantVolume
  apply Measure.ae_smul_measure
  apply (ae_map_iff (continuous_crossoverConeEndpointChart k).measurable.aemeasurable
    (measurableSet_crossoverPositiveCone (k+1))).mpr
  filter_upwards with p
  have h : crossoverConeEndpointChart k p ∈ range (crossoverPositiveConeChartMap k) := ⟨p,rfl⟩
  rw [range_crossoverPositiveConeChartMap] at h
  exact h

instance (k : ℕ) : SFinite (crossoverConeInvariantVolume k) := by
  unfold crossoverConeInvariantVolume crossoverCholeskySequentialHaarMeasure
  infer_instance

def crossoverConeInvariantPositiveVolume (k : ℕ) : Measure P[k+1] :=
  (crossoverConeInvariantVolume k).map crossoverPositiveConeLift

instance (k : ℕ) : SFinite (crossoverConeInvariantPositiveVolume k) := by
  unfold crossoverConeInvariantPositiveVolume
  infer_instance

theorem map_val_crossoverConeInvariantPositiveVolume (k : ℕ) :
    (crossoverConeInvariantPositiveVolume k).map Subtype.val = crossoverConeInvariantVolume k := by
  unfold crossoverConeInvariantPositiveVolume
  rw [Measure.map_map measurable_subtype_coe (measurable_crossoverPositiveConeLift (k+1))]
  calc
    _ = (crossoverConeInvariantVolume k).map id := by
      apply Measure.map_congr
      filter_upwards [ae_crossoverConeInvariantVolume_posDef k] with Q hQ
      exact crossoverPositiveConeLift_val hQ
    _ = _ := Measure.map_id

theorem crossoverFreeWeylConeKernel_eq_invariantPositiveDensity {T : ℝ} (hT : 0<T)
    (k : ℕ) (P : P[k+1]) :
    crossoverFreeWeylConeKernel T k P =
      (crossoverConeInvariantPositiveVolume k).withDensity (fun Q ↦ crossoverConeHeatTransitionDensity k T P Q.val) := by
  let η := crossoverConeInvariantPositiveVolume k
  let e : P[k+1] → M[k+1] := Subtype.val
  let f := crossoverConeHeatTransitionDensity k T P
  have hEmb : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe (measurableSet_crossoverPositiveCone (k+1))
  have hf : Measurable f := measurable_crossoverConeHeatTransitionDensity k T P
  apply hEmb.map_injective
  change (crossoverFreeWeylConeKernel T k P).map e = (η.withDensity (fun Q ↦ f (e Q))).map e
  rw [map_withDensity_comp_measurable η hEmb.measurable hf]
  change (crossoverFreeWeylConeKernel T k P).map Subtype.val =
    ((crossoverConeInvariantPositiveVolume k).map Subtype.val).withDensity f
  rw [map_val_crossoverConeInvariantPositiveVolume]
  exact map_val_crossoverFreeWeylConeKernel_eq_heatTransitionDensity hT k P

theorem measurable_crossoverConePositiveHeatTransitionDensity (k : ℕ) (T : ℝ) :
    Measurable (fun p : P[k+1] × P[k+1] ↦ crossoverConeHeatTransitionDensity k T p.1 p.2.val) := by
  let e : P[k+1] × P[k+1] → P[k+1] × M[k+1] := Prod.map id Subtype.val
  let f (p : P[k+1] × M[k+1]) := crossoverConeHeatTransitionDensity k T p.1 p.2
  have he : Measurable e := measurable_id.prodMap measurable_subtype_coe
  have hf : Measurable f := measurable_crossoverConeHeatTransitionDensity_joint k T
  change Measurable (f ∘ e)
  exact hf.comp he

set_option maxHeartbeats 1500000 in
theorem crossoverConeFreePairMeasure_eq_invariantPositiveDensity {S R : ℝ} (hS : 0<S) (hR : 0<R)
    (k : ℕ) :
    let η := crossoverConeInvariantPositiveVolume k
    crossoverConeFreePairMeasure k S R = (η.prod η).withDensity
      (fun p ↦ crossoverConeIdentityHeatDensity k S p.1.val *
        crossoverConeHeatTransitionDensity k R p.1 p.2.val) := by
  intro η
  let I := crossoverConeDiagonalState (0:V[k+1])
  let K := Kernel.const P[k+1] η
  let f (P : P[k+1]) := crossoverConeIdentityHeatDensity k S P.val
  let g (P Q : P[k+1]) := crossoverConeHeatTransitionDensity k R P Q.val
  have hf : Measurable f := (measurable_crossoverConeIdentityHeatDensity k S).comp measurable_subtype_coe
  have hg : Measurable (uncurry g) := measurable_crossoverConePositiveHeatTransitionDensity k R
  have h₁ : crossoverFreeWeylConeKernel S k I = η.withDensity f := by
    rw [crossoverFreeWeylConeKernel_eq_invariantPositiveDensity hS k I]
    simp only [I,f,crossoverConeHeatTransitionDensity_identity]
    rfl
  have h₂ : crossoverFreeWeylConeKernel R k = K.withDensity g := by
    ext P : 1
    rw [crossoverFreeWeylConeKernel_eq_invariantPositiveDensity hR k P,Kernel.withDensity_apply _ hg]
    rfl
  have hMarkov : IsMarkovKernel (K.withDensity g) := by rw [←h₂]; infer_instance
  unfold crossoverConeFreePairMeasure
  change (crossoverFreeWeylConeKernel S k I) ⊗ₘ crossoverFreeWeylConeKernel R k = _
  rw [h₁,h₂,Measure.withDensity_compProd_withDensity hf hg]
  unfold K
  rw [Measure.compProd_const]

theorem map_crossoverPinnedWeylConeBridgeLaw_pair_at_times_invariantPositiveDensity
    {T : ℝ} (hT : 0<T) (k : ℕ) (u w : unitInterval) (hu₀ : 0<u) (huw : u<w) (hw : w<1) :
    let S := T*((u:ℝ)-0)
    let R := T*((w:ℝ)-(u:ℝ))
    let U := T*(1-(w:ℝ))
    let η := crossoverConeInvariantPositiveVolume k
    (crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1]).map (fun p ↦ (p u,p w)) =
      ((η.prod η).withDensity (fun p ↦ crossoverConeIdentityHeatDensity k S p.1.val *
        crossoverConeHeatTransitionDensity k R p.1 p.2.val *
          (crossoverConeHeatTransitionDensity k U p.2 1 / crossoverConeIdentityHeatDensity k T 1))).map
          (Prod.map Subtype.val Subtype.val) := by
  intro S R U η
  let hS : 0<S := mul_pos hT (sub_pos.mpr hu₀)
  let hR : 0<R := mul_pos hT (sub_pos.mpr huw)
  let f (p : P[k+1] × P[k+1]) :=
    crossoverConeIdentityHeatDensity k S p.1.val * crossoverConeHeatTransitionDensity k R p.1 p.2.val
  let g (p : P[k+1] × P[k+1]) :=
    crossoverConeHeatTransitionDensity k U p.2 1 / crossoverConeIdentityHeatDensity k T 1
  have hf : Measurable f :=
    ((measurable_crossoverConeIdentityHeatDensity k S).comp (measurable_subtype_coe.comp measurable_fst)).mul
      (measurable_crossoverConePositiveHeatTransitionDensity k R)
  have hg : Measurable g := ((measurable_crossoverConeHeatTransitionDensity_left k U 1).comp measurable_snd).div
    measurable_const
  rw [map_crossoverPinnedWeylConeBridgeLaw_pair_at_times_heat hT k u w hu₀ huw hw,
    crossoverConeFreePairMeasure_eq_invariantPositiveDensity hS hR k]
  change (((η.prod η).withDensity f).withDensity g).map (Prod.map Subtype.val Subtype.val) = _
  rw [← withDensity_mul _ hf hg]
  rfl

end NHBandPoisson
