module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Real

/-! Simultaneous subsequence extraction for a countable family of
events with vanishing probabilities. -/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal Topology

namespace NHBandPoisson

theorem exists_strictMono_ae_eventually_avoids_countable_events {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (E : ℕ → ℕ → Set Ω)
    (hE : ∀ i, Tendsto (fun n ↦ μ.real (E i n)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ, ∀ i, ∀ᶠ n in atTop, x ∉ E i (φ n) := by
  let U (j n : ℕ) := ⋃ i ∈ Finset.range (j + 1), E i n
  have hU (j : ℕ) : Tendsto (fun n ↦ μ.real (U j n)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun n ↦ measureReal_biUnion_finset_le (μ := μ) _ (fun i ↦ E i n))
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.range (j + 1)) (fun i _ ↦ hE i)
  have hProb (j : ℕ) : Tendsto (fun n ↦ μ (U j n)) atTop (𝓝 0) := by
    have he : ENNReal.ofReal ∘ (fun n ↦ μ.real (U j n)) = fun n ↦ μ (U j n) :=
      funext fun n ↦ ofReal_measureReal (measure_ne_top μ (U j n))
    simpa only [he, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp (hU j)
  let t (j : ℕ) := (2 : ℝ≥0∞)⁻¹ ^ j
  have ht (j : ℕ) : 0 < t j :=
    pos_iff_ne_zero.mpr (pow_ne_zero _ (by simp))
  obtain ⟨φ, hφ, hSmall⟩ := extraction_forall_of_eventually fun j ↦
    (hProb j).eventually (gt_mem_nhds (ht j))
  have hFinite : (∑' j, μ (U j (φ j))) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum fun j ↦ (hSmall j).le)
    simpa only [t, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv] using ENNReal.ofNat_ne_top
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [ae_eventually_notMem hFinite] with x hx
  intro i
  filter_upwards [hx, eventually_ge_atTop i] with n hn hni
  intro hi
  exact hn (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hni), hi⟩⟩)

end NHBandPoisson
