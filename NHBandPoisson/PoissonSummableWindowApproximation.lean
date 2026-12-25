module

public import NHBandPoisson.MarkedSpectralWindowCount
public import NHBandPoisson.PlanarBorelWindowApproximation
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! A fixed bounded Borel window admits continuity-window approximations
whose symmetric differences eventually contain no Poisson point. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology symmDiff

namespace NHBandPoisson.PlanarPoissonSample

theorem measure_atoms_ne_zero_le_area {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    law {x | atoms x B ≠ 0} ≤ volume B := by
  let U := {x | atoms x B ≠ 0}
  have hM : Measurable (fun x : State ↦ atoms x B) := measurable_atoms_apply hB
  have hU : MeasurableSet U := (measurableSet_eq_fun hM measurable_const).compl
  change law U ≤ _
  rw [← lintegral_atoms_apply hB, ← lintegral_indicator_one hU]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx, Pi.one_apply]
    obtain ⟨n, hn⟩ := exists_nat_atoms_apply_of_bounded x hB hBb
    change 1 ≤ atoms x B
    rw [hn]
    have hN : n ≠ 0 := fun h ↦ hx (by simp [hn, h])
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
  · rw [indicator_of_notMem hx]
    exact zero_le

theorem ae_eventually_atoms_eq_zero_of_summable_area (B : ℕ → Set ℂ)
    (hB : ∀ k, MeasurableSet (B k)) (hBb : ∀ k, Bornology.IsBounded (B k))
    (hSum : (∑' k, volume (B k)) ≠ ∞) :
    ∀ᵐ x ∂law, ∀ᶠ k in atTop, atoms x (B k) = 0 := by
  let U (k : ℕ) := {x | atoms x (B k) ≠ 0}
  have h := ae_eventually_notMem (μ := law) (s := U)
    (ne_top_of_le_ne_top hSum (ENNReal.tsum_le_tsum (fun k ↦ measure_atoms_ne_zero_le_area (hB k) (hBb k))))
  exact h.mono fun x hx ↦ hx.mono (fun k hk ↦ not_not.mp hk)

end NHBandPoisson.PlanarPoissonSample

namespace NHBandPoisson.MarkedPoissonSample

theorem exists_compact_spectralWindowApproximation {B : Set ℂ}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    ∃ C : ℕ → Set ℂ, (∀ k, IsCompact (C k)) ∧ (∀ k, volume (frontier (C k)) = 0) ∧
      ∀ᵐ x ∂law, ∀ᶠ k in atTop, spectralWindowCount (B ∆ C k) x = 0 := by
  obtain ⟨R, _, hBR⟩ := hBb.subset_ball_lt 0 (0 : ℂ)
  let d (k : ℕ) : ℝ≥0∞ := ((2 : ℝ≥0∞)⁻¹) ^ k
  have hD (k : ℕ) : d k ≠ 0 := pow_ne_zero _ (by simp)
  have hApprox (k : ℕ) :
      ∃ C : Set ℂ, IsCompact C ∧ volume (frontier C) = 0 ∧ volume (B ∆ C) < d k := by
    obtain ⟨C, hC, hFr, _, hVol⟩ := exists_compact_areaNullFrontier_symmDiff_lt hB
      (FinitePlanarPoisson.boundedWindow_volume_lt_top hBb).ne isOpen_ball hBR (hD k)
    exact ⟨C, hC, hFr, hVol⟩
  choose C hC hFr hVol using hApprox
  refine ⟨C, hC, hFr, ?_⟩
  let U k := B ∆ C k
  have hU k : MeasurableSet (U k) := hB.symmDiff (hC k).measurableSet
  have hUb k : Bornology.IsBounded (U k) := (hBb.union (hC k).isBounded).subset symmDiff_subset_union
  have hSumD : (∑' k, d k) ≠ ∞ := by
    simpa only [d, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv] using ENNReal.ofNat_ne_top
  have hSum : (∑' k, volume (U k)) ≠ ∞ :=
    ne_top_of_le_ne_top hSumD (ENNReal.tsum_le_tsum (fun k ↦ (hVol k).le))
  have hPlanar := PlanarPoissonSample.ae_eventually_atoms_eq_zero_of_summable_area U hU hUb hSum
  have h := ae_of_ae_map measurable_forgetLocations.aemeasurable (map_law_forgetLocations.symm ▸ hPlanar)
  exact h.mono fun x hx ↦ hx.mono fun k hk ↦ by simp [spectralWindowCount, U, hk]

end NHBandPoisson.MarkedPoissonSample
