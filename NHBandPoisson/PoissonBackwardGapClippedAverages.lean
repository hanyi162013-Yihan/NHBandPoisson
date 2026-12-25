module

public import NHBandPoisson.PoissonBackwardGapLocalCount
public import NHBandPoisson.PoissonLocalSwitchStatisticAverages
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The averages of bounded truncations of unit-interval predecessor
gap counts converge almost surely to their stationary expectations. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem map_law_backwardGapMarkCount_unit (a : ℝ) {K : Set ℝ≥0∞} (hK : MeasurableSet K) :
    law.map (backwardGapMarkCount (Ioo a (a+1)) K) = law.map (backwardGapMarkCount (Ioo 0 1) K) := by
  let G (b : ℝ) (M : LocallyFiniteBorelObservation ℝ) := lineBackwardGapMeasure M (Ioo b (b+1) ×ˢ K)
  have hG (b : ℝ) : Measurable (G b) :=
    (Measure.measurable_coe (measurableSet_Ioo.prod hK)).comp measurable_lineBackwardGapMeasure
  have hShift : G a = G 0 ∘ translateLineSwitchObservation a := by
    funext M
    change lineBackwardGapMeasure M (Ioo a (a+1) ×ˢ K) =
      lineBackwardGapMeasure (translateLineSwitchObservation a M) (Ioo (0:ℝ) (0+1) ×ˢ K)
    rw [lineBackwardGapMeasure_translate,Measure.map_apply (measurable_translateBackwardGapMark a)
      (measurableSet_Ioo.prod hK)]
    congr 1
    ext x
    change ((a < x.1 ∧ x.1 < a+1) ∧ x.2 ∈ K) ↔ ((0 < x.1-a ∧ x.1-a < 0+1) ∧ x.2 ∈ K)
    exact and_congr (by constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]) Iff.rfl
  have hM := measurable_poissonLineSwitchObservation
  have hT := measurable_translateLineSwitchObservation a
  have h0 : G 0 ∘ poissonLineSwitchObservation = backwardGapMarkCount (Ioo 0 1) K := by
    funext p
    change lineBackwardGapMeasure (poissonLineSwitchObservation p) (Ioo (0:ℝ) (0+1) ×ˢ K) = _
    rw [zero_add,backwardGapMarkCount]
  rw [← h0]
  change law.map (G a ∘ poissonLineSwitchObservation) = law.map (G 0 ∘ poissonLineSwitchObservation)
  rw [hShift]
  change law.map (G 0 ∘ (translateLineSwitchObservation a ∘ poissonLineSwitchObservation)) =
    law.map (G 0 ∘ poissonLineSwitchObservation)
  rw [← Measure.map_map (hG 0) (hT.comp hM),← Measure.map_map hT hM,
    map_law_translateLineSwitchObservation a,Measure.map_map (hG 0) hM]

def clippedUnitBackwardGapCount (m : ℕ) (a : ℝ) (K : Set ℝ≥0∞) (p : State) : ℝ :=
  min ((m:ℝ)+1) (backwardGapMarkCount (Ioo a (a+1)) K p).toReal

theorem measurable_clippedUnitBackwardGapCount (m : ℕ) (a : ℝ) {K : Set ℝ≥0∞} (hK : MeasurableSet K) :
    Measurable (clippedUnitBackwardGapCount m a K) :=
  measurable_const.min ((measurable_backwardGapMarkCount measurableSet_Ioo hK).ennreal_toReal)

theorem integral_clippedUnitBackwardGapCount_shift (m : ℕ) (a : ℝ)
    {K : Set ℝ≥0∞} (hK : MeasurableSet K) :
    (∫ p, clippedUnitBackwardGapCount m a K p ∂law) = ∫ p, clippedUnitBackwardGapCount m 0 K p ∂law := by
  let f (x : ℝ≥0∞) := min ((m:ℝ)+1) x.toReal
  have hf : Measurable f := measurable_const.min ENNReal.measurable_toReal
  have hC (b : ℝ) : Measurable (backwardGapMarkCount (Ioo b (b+1)) K) :=
    measurable_backwardGapMarkCount measurableSet_Ioo hK
  change (∫ p, f (backwardGapMarkCount (Ioo a (a+1)) K p) ∂law) =
    ∫ p, f (backwardGapMarkCount (Ioo (0:ℝ) (0+1)) K p) ∂law
  rw [← integral_map (hC a).aemeasurable hf.aestronglyMeasurable,map_law_backwardGapMarkCount_unit a hK]
  simpa only [zero_add] using
    (integral_map (μ := law) (hC 0).aemeasurable hf.aestronglyMeasurable)

set_option maxHeartbeats 8500000 in
theorem ae_tendsto_clippedUnitBackwardGapAverage {R : ℝ} (hR : 0 ≤ R) (m : ℕ)
    {K : Set ℝ≥0∞} (hK : MeasurableSet K) :
    ∀ᵐ p ∂law, Tendsto (fun n ↦ partialObservationSum
      (fun j ↦ clippedUnitBackwardGapCount m (j:ℝ) (K ∩ Iio (ENNReal.ofReal R))) n p/(n:ℝ)) atTop
      (𝓝 (∫ p, clippedUnitBackwardGapCount m 0 (K ∩ Iio (ENNReal.ofReal R)) p ∂law)) := by
  let C := (m:ℝ)+1
  let B := K ∩ Iio (ENNReal.ofReal R)
  let F (j : ℕ) (N : Measure ℝ) :=
    min C (localizedUnitBackwardGapCount (j:ℝ) R K N).toReal / C
  have hC : 0 < C := by dsimp [C]; positivity
  have hB : MeasurableSet B := hK.inter measurableSet_Iio
  have hF (j : ℕ) : Measurable (F j) :=
    (measurable_const.min (measurable_localizedUnitBackwardGapCount _ R hK).ennreal_toReal).div_const C
  have hEq (j : ℕ) (p : State) :
      F j (poissonLocalLineSwitchMeasure ((j:ℝ)+(-R)) (R+1) p) =
        clippedUnitBackwardGapCount m (j:ℝ) B p / C := by
    unfold F clippedUnitBackwardGapCount
    rw [← sub_eq_add_neg,localizedUnitBackwardGapCount_eq _ hR hK]
  have hMean (j : ℕ) :
      (∫ p,F j (poissonLocalLineSwitchMeasure ((j:ℝ)+(-R)) (R+1) p) ∂law) =
        (∫ p,clippedUnitBackwardGapCount m 0 B p ∂law)/C := by
    simp_rw [hEq,integral_div,integral_clippedUnitBackwardGapCount_shift m (j:ℝ) hB]
  filter_upwards [ae_tendsto_poissonLocalSwitchStatisticAverage (-R) (by linarith : 1 ≤ R+1) F hF
    (fun j N ↦ div_nonneg (le_min hC.le ENNReal.toReal_nonneg) hC.le)
    (fun j N ↦ (div_le_one hC).mpr (min_le_left _ _)) hMean] with p hp
  have h := hp.const_mul C
  have hTarget :
      C*((∫ p,clippedUnitBackwardGapCount m 0 B p ∂law)/C) =
        ∫ p,clippedUnitBackwardGapCount m 0 B p ∂law := by field_simp
  rw [hTarget] at h
  apply h.congr
  intro n
  rw [← mul_div_assoc]
  unfold partialObservationSum
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change C * F j (poissonLocalLineSwitchMeasure ((j:ℝ)+(-R)) (R+1) p) =
    clippedUnitBackwardGapCount m (j:ℝ) B p
  rw [hEq]
  field_simp

theorem tendsto_integral_clippedUnitBackwardGapCount {K : Set ℝ≥0∞} (hK : MeasurableSet K) :
    Tendsto (fun m : ℕ ↦ ∫ p, clippedUnitBackwardGapCount m 0 K p ∂law) atTop
      (𝓝 (poissonBackwardGapIntensity.real K)) := by
  let N := backwardGapMarkCount (Ioo (0:ℝ) (0+1)) K
  have hN : Measurable N := measurable_backwardGapMarkCount measurableSet_Ioo hK
  have hLin : (∫⁻ p,N p ∂law) = poissonBackwardGapIntensity K := by
    rw [lintegral_backwardGapMarkCount measurableSet_Ioo hK,Real.volume_Ioo,zero_add,sub_zero,ENNReal.ofReal_one,one_mul]
  have hInt : Integrable (fun p ↦ (N p).toReal) law :=
    integrable_toReal_of_lintegral_ne_top hN.aemeasurable (hLin.symm ▸ measure_ne_top _ _)
  have hE : (∫ p,(N p).toReal ∂law) = poissonBackwardGapIntensity.real K := by
    rw [integral_toReal hN.aemeasurable (ae_of_all _ (backwardGapMarkCount_Ioo_lt_top 0 (0+1) K)),hLin]
    rfl
  rw [← hE]
  apply tendsto_integral_of_dominated_convergence (fun p ↦ (N p).toReal)
    (fun m ↦ (measurable_clippedUnitBackwardGapCount m 0 hK).aestronglyMeasurable) hInt
  · intro m
    apply ae_of_all
    intro p
    have hNn : 0 ≤ (N p).toReal := ENNReal.toReal_nonneg
    change ‖min ((m:ℝ)+1) (N p).toReal‖ ≤ _
    rw [Real.norm_of_nonneg (le_min (by positivity) hNn)]
    exact min_le_right _ _
  · apply ae_of_all
    intro p
    apply tendsto_const_nhds.congr'
    obtain ⟨m,hm⟩ := exists_nat_gt (N p).toReal
    filter_upwards [eventually_ge_atTop m] with k hk
    have h : (N p).toReal ≤ (k:ℝ)+1 := by
      have hmk : (m:ℝ) ≤ k := by exact_mod_cast hk
      linarith
    change (N p).toReal = min ((k:ℝ)+1) (N p).toReal
    exact (min_eq_right h).symm

end NHBandPoisson.PlanarPoissonSample
