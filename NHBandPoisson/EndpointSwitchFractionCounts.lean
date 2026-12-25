module

public import NHBandPoisson.BulkEndpointSwitchFractionLaw
public import NHBandPoisson.OpenUnitUniformScaling
public import NHBandPoisson.CountingMeasureInjectiveMap

/-! The fraction observations count actual geometric ties. Their
Poisson mean measure on the unit interval is the arclength intensity
times the length of the segment. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

open PlanarPoissonSample

private theorem injective_div_const_real {r : ℝ} (hr : r ≠ 0) :
    Injective (fun t : ℝ ↦ t/r) :=
  fun _ _ h ↦ (div_left_inj' hr).mp h

theorem bandJointEndpointSwitchFractionObservation_measure_eq_count {I : Type*} {W L : ℕ}
    (s : ℝ) (z : ℂ) (a b : I → ℂ) (A : BandMatrix W L) (i : I) (v : Bool)
    (hab : a i ≠ b i)
    (hFinite : (segmentEndpointTieFractions (bandSegmentUnfoldedPoints s z (cutPairView A v)) (a i) (b i)).Finite) :
    ((bandJointEndpointSwitchFractionObservation s z a b A i v).finiteMeasure : Measure ℝ) =
      Measure.count.restrict (segmentEndpointTieFractions
        (bandSegmentUnfoldedPoints s z (cutPairView A v)) (a i) (b i)) := by
  let x := bandSegmentUnfoldedPoints s z (cutPairView A v)
  let u := segmentEndpointDirection (a i) (b i)
  let r := ‖b i-a i‖
  let y (j : Fin (Fintype.card (Site W L))) := u⁻¹*(x j-a i)
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm)
  have hf : Measurable (fun t : ℝ ↦ t/r) := measurable_id.div_const r
  have hSet : segmentEndpointTieFractions x (a i) (b i) =
      (fun t ↦ t/r) '' (nearestTieTimes y ∩ Ioo 0 r) := by
    rw [segmentEndpointTieFractions_eq_image x hab,affineNearestTieTimes_eq_normalized x _ _
      (norm_segmentEndpointDirection hab)]
  have hFin : (nearestTieTimes y ∩ Ioo 0 r).Finite := by
    rw [hSet,finite_image_iff (injective_div_const_real hr).injOn] at hFinite
    exact hFinite
  have hRaw : (segmentPairTime y '' segmentProperTiePairs y r).Finite :=
    hFin.subset (image_segmentProperTiePairs_subset y r)
  change (segmentSwitchFiniteMeasure y r : Measure ℝ).map (fun t ↦ t/r) =
    Measure.count.restrict (segmentEndpointTieFractions x (a i) (b i))
  rw [segmentSwitchFiniteMeasure_coe_of_finite_image y r hRaw,image_segmentProperTiePairs_eq_of_finite y r hFin,
    map_count_restrict_of_injective hf (injective_div_const_real hr),hSet]

theorem ae_poissonDiagonalEndpointSwitchFractionObservation_measure_eq_count
    {I : Type*} (a b : I → ℂ) (i : I) (v : Bool) (hab : a i ≠ b i) :
    ∀ᵐ p ∂law, ((poissonDiagonalEndpointSwitchFractionObservation a b p i v).finiteMeasure : Measure ℝ) =
      Measure.count.restrict (segmentEndpointTieFractions (radialSpectralPoint p) (a i) (b i)) := by
  let u := segmentEndpointDirection (a i) (b i)
  let r := ‖b i-a i‖
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm)
  have hf : Measurable (fun t : ℝ ↦ t/r) := measurable_id.div_const r
  filter_upwards [ae_affineSwitchObservation_measure_eq_count (a i) u (norm_segmentEndpointDirection hab)]
    with p h
  change ((affineSwitchObservation (a i) u p).measure.restrict (Ioo 0 r)).map (fun t ↦ t/r) = _
  rw [h,Measure.restrict_restrict measurableSet_Ioo,inter_comm,
    map_count_restrict_of_injective hf (injective_div_const_real hr),
    ← segmentEndpointTieFractions_eq_image _ hab]

theorem lintegral_poissonDiagonalEndpointSwitchFractionObservation_eq
    {I : Type*} (a b : I → ℂ) (i : I) (v : Bool) (hab : a i ≠ b i)
    {B : Set ℝ} (hB : MeasurableSet B) :
    (∫⁻ p, ((poissonDiagonalEndpointSwitchFractionObservation a b p i v).finiteMeasure : Measure ℝ) B ∂law) =
      ENNReal.ofReal ((4/Real.pi)*‖b i-a i‖)*openUnitUniform B := by
  let u := segmentEndpointDirection (a i) (b i)
  let r := ‖b i-a i‖
  let f (t : ℝ) := t/r
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  have hf : Measurable f := measurable_id.div_const r
  have hV : volume (f ⁻¹' B ∩ Ioo 0 r) = ENNReal.ofReal r*openUnitUniform B := by
    have h := congrArg (fun μ : Measure ℝ ↦ μ B) (map_volume_openInterval_div hr)
    rwa [Measure.map_apply hf hB,Measure.restrict_apply (hf hB),Measure.smul_apply,smul_eq_mul] at h
  change (∫⁻ p, ((affineSwitchObservation (a i) u p).measure.restrict (Ioo 0 r)).map f B ∂law) =
    ENNReal.ofReal ((4/Real.pi)*r)*openUnitUniform B
  simp_rw [Measure.map_apply hf hB,Measure.restrict_apply (hf hB)]
  rw [lintegral_affineSwitchObservation_eq ((hf hB).inter measurableSet_Ioo) _ _ (norm_segmentEndpointDirection hab),
    hV,ENNReal.ofReal_mul (by positivity),mul_assoc]

end NHBandPoisson
