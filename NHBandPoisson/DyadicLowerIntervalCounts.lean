module

public import NHBandPoisson.UnitDyadicGrid
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-! Approaching a time from dyadic lower approximations preserves
the count in an open interval in the limit. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem tendsto_unitDyadicLower_mul (t : unitInterval) (r : ℝ) :
    Tendsto (fun m : ℕ ↦ (unitDyadicLower m t:ℝ)*r) atTop (𝓝 ((t:ℝ)*r)) :=
  (continuous_subtype_val.continuousAt.tendsto.comp (tendsto_unitDyadicLower t)).mul_const r

theorem iUnion_Ioo_unitDyadicLower_mul (t : unitInterval) {r : ℝ} (hr : 0 ≤ r) :
    (⋃ m : ℕ, Ioo 0 ((unitDyadicLower m t:ℝ)*r)) = Ioo 0 ((t:ℝ)*r) := by
  ext x
  simp only [mem_iUnion,mem_Ioo]
  constructor
  · rintro ⟨m,hx,hX⟩
    exact ⟨hx,hX.trans_le (mul_le_mul_of_nonneg_right (unitDyadicLower_le m t) hr)⟩
  · rintro ⟨hx,hX⟩
    obtain ⟨m,hm⟩ := ((tendsto_unitDyadicLower_mul t r).eventually (lt_mem_nhds hX)).exists
    exact ⟨m,hx,hm⟩

theorem tendsto_measureReal_Ioo_unitDyadicLower_mul (μ : Measure ℝ) (t : unitInterval)
    {r : ℝ} (hr : 0 ≤ r) (hFin : μ (Ioo 0 ((t:ℝ)*r)) ≠ ∞) :
    Tendsto (fun m : ℕ ↦ μ.real (Ioo 0 ((unitDyadicLower m t:ℝ)*r))) atTop
      (𝓝 (μ.real (Ioo 0 ((t:ℝ)*r)))) := by
  have hM : Monotone (fun m : ℕ ↦ Ioo 0 ((unitDyadicLower m t:ℝ)*r)) := fun _ _ h ↦
    Ioo_subset_Ioo_right (mul_le_mul_of_nonneg_right (monotone_unitDyadicLower_mesh t h) hr)
  have h := tendsto_measure_iUnion_atTop (μ:=μ) hM
  rw [iUnion_Ioo_unitDyadicLower_mul t hr] at h
  exact (ENNReal.continuousAt_toReal hFin).tendsto.comp h

theorem eventually_ncard_inter_Ioo_unitDyadicLower_mul_eq (T : Set ℝ) (t : unitInterval)
    {r : ℝ} (hr : 0 ≤ r) (hFin : (T ∩ Ioo 0 ((t:ℝ)*r)).Finite) :
    ∀ᶠ m : ℕ in atTop, (T ∩ Ioo 0 ((unitDyadicLower m t:ℝ)*r)).ncard =
      (T ∩ Ioo 0 ((t:ℝ)*r)).ncard := by
  have h : ∀ᶠ m : ℕ in atTop, ∀ x ∈ T ∩ Ioo 0 ((t:ℝ)*r),
      x ∈ T ∩ Ioo 0 ((unitDyadicLower m t:ℝ)*r) := by
    apply hFin.eventually_all.mpr
    intro x hx
    filter_upwards [(tendsto_unitDyadicLower_mul t r).eventually (lt_mem_nhds hx.2.2)] with m hm
    exact ⟨hx.1,hx.2.1,hm⟩
  filter_upwards [h] with m hm
  have hL : ((unitDyadicLower m t:ℝ)*r) ≤ (t:ℝ)*r :=
    mul_le_mul_of_nonneg_right (unitDyadicLower_le m t) hr
  have he : T ∩ Ioo 0 ((unitDyadicLower m t:ℝ)*r) = T ∩ Ioo 0 ((t:ℝ)*r) :=
    (inter_subset_inter_right T (Ioo_subset_Ioo_right hL)).antisymm (fun x hx ↦ hm x hx)
  rw [he]

end NHBandPoisson
