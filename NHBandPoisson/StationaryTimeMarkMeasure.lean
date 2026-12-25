module

public import NHBandPoisson.PoissonLineSwitchIntensity
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! A translation invariant measure of times and marks with finite
time intensity factors as Lebesgue time times one finite mark measure. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

def unitIntervalMarkIntensity {Y : Type*} [MeasurableSpace Y]
    (M : Measure (ℝ × Y)) : Measure Y :=
  (M.restrict (Prod.fst ⁻¹' Ioo (0:ℝ) 1)).map Prod.snd

theorem unitIntervalMarkIntensity_apply {Y : Type*} [MeasurableSpace Y]
    (M : Measure (ℝ × Y)) {B : Set Y} (hB : MeasurableSet B) :
    unitIntervalMarkIntensity M B = M (Ioo 0 1 ×ˢ B) := by
  rw [unitIntervalMarkIntensity,Measure.map_apply measurable_snd hB,
    Measure.restrict_apply (measurable_snd hB),inter_comm,← Set.prod_eq]

theorem unitIntervalMarkIntensity_univ {Y : Type*} [MeasurableSpace Y]
    (M : Measure (ℝ × Y)) {c : ℝ≥0∞} (hFst : M.map Prod.fst = c • volume) :
    unitIntervalMarkIntensity M univ = c := by
  rw [unitIntervalMarkIntensity_apply M MeasurableSet.univ,Set.prod_eq,preimage_univ,inter_univ,
    ← Measure.map_apply measurable_fst measurableSet_Ioo,hFst,Measure.smul_apply,smul_eq_mul,
    Real.volume_Ioo,sub_zero,ENNReal.ofReal_one,mul_one]

theorem measure_eq_volume_prod_unitIntervalMarkIntensity {Y : Type*} [MeasurableSpace Y]
    (M : Measure (ℝ × Y)) {c : ℝ≥0∞} (hc : c ≠ ∞) (hFst : M.map Prod.fst = c • volume)
    (hShift : ∀ a : ℝ, M.map (fun w ↦ (w.1-a,w.2)) = M) :
    M = (volume : Measure ℝ).prod (unitIntervalMarkIntensity M) := by
  have : IsFiniteMeasure (unitIntervalMarkIntensity M) :=
    ⟨(unitIntervalMarkIntensity_univ M hFst).trans_lt (lt_top_iff_ne_top.mpr hc)⟩
  symm
  apply Measure.prod_eq
  intro A B hA hB
  let Q := (M.restrict (Prod.snd ⁻¹' B)).map Prod.fst
  have hQ {S : Set ℝ} (hS : MeasurableSet S) : Q S = M (S ×ˢ B) := by
    rw [Measure.map_apply measurable_fst hS,Measure.restrict_apply (measurable_fst hS),← Set.prod_eq]
  have hBound : Q ≤ c • (volume : Measure ℝ) := by
    rw [← hFst]
    exact Measure.map_mono Measure.restrict_le_self measurable_fst
  have : IsLocallyFiniteMeasure (c • (volume : Measure ℝ)) := volume.isLocallyFiniteMeasure_smul hc
  have : IsLocallyFiniteMeasure Q := Measure.isLocallyFiniteMeasure_of_le hBound
  have : Q.IsAddLeftInvariant := by
    refine ⟨fun a ↦ ?_⟩
    ext S hS
    have hf : Measurable (a + · : ℝ → ℝ) := measurable_const.add measurable_id
    rw [Measure.map_apply hf hS,hQ (hf hS),hQ hS]
    have hG : Measurable (fun w : ℝ × Y ↦ (w.1-(-a),w.2)) :=
      (measurable_fst.sub_const (-a)).prodMk measurable_snd
    have h := congrArg (fun μ : Measure (ℝ × Y) ↦ μ (S ×ˢ B)) (hShift (-a))
    rw [Measure.map_apply hG (hS.prod hB)] at h
    have hSet : (fun w : ℝ × Y ↦ (w.1-(-a),w.2)) ⁻¹' (S ×ˢ B) = ((a + ·) ⁻¹' S) ×ˢ B := by
      ext p
      simp only [mem_preimage,mem_prod,sub_neg_eq_add,add_comm a]
    rwa [hSet] at h
  let d := Measure.addHaarScalarFactor Q (volume : Measure ℝ)
  have hd : Q = d • (volume : Measure ℝ) := Measure.isAddLeftInvariant_eq_smul Q volume
  have hUnit : d = unitIntervalMarkIntensity M B := by
    have h := congrArg (fun μ : Measure ℝ ↦ μ (Ioo 0 1)) hd
    rw [hQ measurableSet_Ioo,← unitIntervalMarkIntensity_apply M hB] at h
    change unitIntervalMarkIntensity M B = (d:ℝ≥0∞)*volume (Ioo 0 1) at h
    rw [Real.volume_Ioo,sub_zero,ENNReal.ofReal_one,mul_one] at h
    exact h.symm
  rw [← hQ hA,hd]
  change (d:ℝ≥0∞)*volume A = volume A*unitIntervalMarkIntensity M B
  rw [hUnit,mul_comm]

end NHBandPoisson
