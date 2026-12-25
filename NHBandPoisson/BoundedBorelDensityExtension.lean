module

public import NHBandPoisson.PoissonExclusionWindowTransfer

/-! An equality of bounded Borel probabilities and density integrals
determines the pushforward measure on the whole space. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson

theorem map_restrict_eq_withDensity_of_boundedBorel
    {X Y : Type*} [MeasurableSpace X] [PseudoMetricSpace Y] [ProperSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasureOnCompacts ν]
    (y₀ : Y) (E : Set X) {F : X → Y} (hF : Measurable F) {g : Y → ℝ} (hg : Measurable g)
    (h₀ : ∀ z, 0 ≤ g z) (h₁ : ∀ z, g z ≤ 1)
    (hLaw : ∀ B : Set Y, MeasurableSet B → Bornology.IsBounded B →
      μ.real (E ∩ F ⁻¹' B) = ∫ z in B, g z ∂ν) :
    (μ.restrict E).map F = ν.withDensity (ENNReal.ofReal ∘ g) := by
  have hBounded (B : Set Y) (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
      (μ.restrict E).map F B = ν.withDensity (ENNReal.ofReal ∘ g) B := by
    rw [Measure.map_apply hF hB, Measure.restrict_apply (hF hB), inter_comm, withDensity_apply _ hB]
    have hNonneg : 0 ≤ᵐ[ν.restrict B] g := ae_of_all _ h₀
    have hOne : Integrable (fun _ : Y ↦ (1 : ℝ)) (ν.restrict B) :=
      integrableOn_const (μ := ν) hBb.measure_lt_top.ne
    have hInt : Integrable g (ν.restrict B) :=
      hOne.mono_nonneg hg.aestronglyMeasurable hNonneg (ae_of_all _ h₁)
    have hFinite := (hasFiniteIntegral_iff_ofReal hNonneg).mp hInt.2
    have h := hLaw B hB hBb
    rw [integral_eq_lintegral_of_nonneg_ae hNonneg hg.aestronglyMeasurable] at h
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) hFinite.ne).mp h
  let W (n : ℕ) := ball y₀ (n : ℝ)
  have hUnion : ⋃ n, W n = univ := by
    refine eq_univ_of_forall fun z ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (dist z y₀)
    exact mem_iUnion.mpr ⟨n, mem_ball.mpr hn⟩
  apply Measure.ext_of_iUnion_eq_univ hUnion
  intro n
  ext B hB
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB]
  exact hBounded _ (hB.inter measurableSet_ball) (isBounded_ball.subset inter_subset_right)

end NHBandPoisson
