module

public import NHBandPoisson.EndpointSwitchFractionCounts
public import NHBandPoisson.BulkAffineSwitchWindowCoupling

/-! Exact counts are eventually preserved in each prescribed
fractional window when its boundary is null and window membership
stabilizes away from the boundary. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

open PlanarPoissonSample

private theorem frontier_preimage_div_const {r : ℝ} (hr : r ≠ 0) (B : Set ℝ) :
    frontier ((fun t ↦ t/r) ⁻¹' B) = (fun t ↦ t/r) ⁻¹' frontier B := by
  have h := (Homeomorph.mulRight₀ r⁻¹ (inv_ne_zero hr)).preimage_frontier B
  simpa only [Homeomorph.coe_mulRight₀,div_eq_mul_inv] using h.symm

private theorem volume_frontier_fractionWindow {r : ℝ} (hr : 0 < r) {B : Set ℝ}
    (hB : volume (frontier B ∩ Ioo 0 1) = 0) :
    volume (frontier ((fun t ↦ t/r) ⁻¹' B) ∩ Ioo 0 r) = 0 := by
  have hg : Measurable (fun t : ℝ ↦ t/r) := measurable_id.div_const r
  have hF : MeasurableSet (frontier B) := isClosed_frontier.measurableSet
  have h := congrArg (fun μ : Measure ℝ ↦ μ (frontier B)) (map_volume_openInterval_div hr)
  rw [Measure.map_apply hg hF,Measure.restrict_apply (hg hF),Measure.smul_apply,smul_eq_mul,
    openUnitUniform,Measure.restrict_apply hF,hB,mul_zero] at h
  simpa only [frontier_preimage_div_const hr.ne'] using h

private theorem ncard_endpointFractionWindow {K : Set ℝ} {r : ℝ} (hr : r ≠ 0) (B : Set ℝ) :
    (((fun t ↦ t/r) '' K) ∩ B).ncard = (K ∩ (fun t ↦ t/r) ⁻¹' B).ncard := by
  rw [← image_inter_preimage,ncard_image_of_injective _ (fun _ _ h ↦ (div_left_inj' hr).mp h)]

set_option maxHeartbeats 18000000 in
theorem exists_bandMovingEndpointSwitchFractionWindowCoupling
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) {I J : Type*} [Countable I] [Countable J]
    (aₙ bₙ : ℕ → I → ℂ) (a b : I → ℂ)
    (hABₙ : ∀ n i, aₙ n i ≠ bₙ n i) (hAB : ∀ i, a i ≠ b i)
    (hA : ∀ i, Tendsto (fun n ↦ aₙ n i) atTop (𝓝 (a i)))
    (hB : ∀ i, Tendsto (fun n ↦ bₙ n i) atTop (𝓝 (b i)))
    (Dₙ : ℕ → I → J → Set ℝ) (D : I → J → Set ℝ)
    (hD : ∀ i j, volume (frontier (D i j) ∩ Ioo 0 1) = 0)
    (hMove : ∀ i j {t : ℝ}, t ∉ frontier (D i j) → ∀ {f : ℕ → ℝ},
      Tendsto f atTop (𝓝 t) → ∀ᶠ n in atTop, f n ∈ Dₙ n i j ↔ t ∈ D i j) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∃ P : Measure ((State × ℝ) × (∀ n, BandMatrix (W n) (L n))),
      P.map Prod.fst = law.prod openUnitUniform ∧
      (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
      ∀ᵐ p ∂P, ∀ i j, ∀ᶠ n in atTop, ∀ v : Bool,
        (segmentEndpointTieFractions (bandSegmentUnfoldedPoints (s n) (z n) (cutPairView (p.2 n) v))
          (aₙ n i) (bₙ n i) ∩ Dₙ n i j).ncard =
        (segmentEndpointTieFractions (radialSpectralPoint p.1.1) (a i) (b i) ∩ D i j).ncard := by
  intro s
  let rₙ n i := ‖bₙ n i-aₙ n i‖
  let r i := ‖b i-a i‖
  have hrₙ n i : 0 < rₙ n i := norm_pos_iff.mpr (sub_ne_zero.mpr (hABₙ n i).symm)
  have hr i : 0 < r i := norm_pos_iff.mpr (sub_ne_zero.mpr (hAB i).symm)
  let Bₙ n i j := (fun t ↦ t/rₙ n i) ⁻¹' Dₙ n i j
  let B i j := (fun t ↦ t/r i) ⁻¹' D i j
  have hR i : Tendsto (fun n ↦ rₙ n i) atTop (𝓝 (r i)) := ((hB i).sub (hA i)).norm
  have hNull i j : volume (frontier (B i j) ∩ Ioo 0 (r i)) = 0 :=
    volume_frontier_fractionWindow (hr i) (hD i j)
  have hStable (i : I) (j : J) {t : ℝ} (ht : t ∉ frontier (B i j)) {f : ℕ → ℝ}
      (hf : Tendsto f atTop (𝓝 t)) : ∀ᶠ n in atTop, f n ∈ Bₙ n i j ↔ t ∈ B i j := by
    have hT : t/r i ∉ frontier (D i j) := by
      change t ∉ frontier ((fun t ↦ t/r i) ⁻¹' D i j) at ht
      rwa [frontier_preimage_div_const (hr i).ne'] at ht
    exact hMove i j hT (hf.div (hR i) (hr i).ne')
  obtain ⟨P,hTarget,hSource,hAS⟩ := exists_bandMovingAffineSwitchWindowFamilyCoupling hOrder
    hδ hδ' W L hW hL hN hScale z hz
    aₙ (fun n i ↦ segmentEndpointDirection (aₙ n i) (bₙ n i)) rₙ
    (fun n i ↦ norm_segmentEndpointDirection (hABₙ n i)) hrₙ
    a (fun i ↦ segmentEndpointDirection (a i) (b i)) r (fun i ↦ norm_segmentEndpointDirection (hAB i)) hr
    hA (fun i ↦ tendsto_segmentEndpointDirection (hA i) (hB i) (hAB i)) hR Bₙ B hNull hStable
  refine ⟨P,hTarget,hSource,?_⟩
  filter_upwards [hAS] with p hp
  intro i j
  filter_upwards [hp i j] with n hn
  intro v
  rw [segmentEndpointTieFractions_eq_image _ (hABₙ n i),segmentEndpointTieFractions_eq_image _ (hAB i),
    ncard_endpointFractionWindow (hrₙ n i).ne',ncard_endpointFractionWindow (hr i).ne']
  exact hn v

end NHBandPoisson
