module

public import NHBandPoisson.UniformConditionedBorelCounts
public import NHBandPoisson.MarkedPoissonNestedWindowBinomial

/-! The finite matrix count in a nested window, conditioned on the
outer count, tends to its binomial law uniformly over bulk centers. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Function
open scoped Topology ENNReal

namespace NHBandPoisson

def BulkUniformNestedWindowBinomialLimit (M : ∀ W L : ℕ, Measure (BandMatrix W L)) (ν : ℕ → ℂ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) → Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ B D : Set ℂ, MeasurableSet B → MeasurableSet D → Bornology.IsBounded D →
      ∀ (hBD : B ⊆ D) (hArea : 0 < volume.real D) (m : ℕ),
        let s n z := Real.sqrt (((W n * L n : ℕ) : ℝ) * ν (W n) z)
        let E n z := {A | scaledBandWindowCount (W := W n) (L := L n) (s n z) z D A = m}
        (∀ᶠ n in atTop, ∀ z ∈ bulk δ, 0 < (M (W n) (L n)).real (E n z)) ∧
          TendstoUniformlyOn (fun n (p : ℂ × Set ℕ) ↦
            ((cond (M (W n) (L n)) (E n p.1)).map (scaledBandWindowCount (s n p.1) p.1 B)).real p.2)
            (fun p ↦ (binomial m (MarkedPoissonSample.windowCountAreaRatio hBD hArea)).real p.2)
            atTop (bulk δ ×ˢ univ)

theorem bulkUniformNestedWindowBinomialLimit_of_conditionalVariation
    {M : ∀ W L : ℕ, Measure (BandMatrix W L)} {ν : ℕ → ℂ → ℝ}
    (hVar : BulkUniformConditionedBorelCountLimit.{0} M ν) : BulkUniformNestedWindowBinomialLimit M ν := by
  intro δ hδ hδ' W L hW hL hN hScale B D hB hD hDb hBD hArea m s E
  let U : Fin 2 → Set ℂ := ![B, D]
  have hU (i : Fin 2) : MeasurableSet (U i) := by
    fin_cases i
    · exact hB
    · exact hD
  have hUb (i : Fin 2) : Bornology.IsBounded (U i) := by
    fin_cases i
    · exact hDb.subset hBD
    · exact hDb
  let C : Set (Fin 2 → ℕ) := {k | k 1 = m}
  have hC : MeasurableSet C := MeasurableSet.of_discrete
  let F : (Fin 2 → ℕ) → ℕ := fun k ↦ k 0
  have hF : Measurable F := Measurable.of_discrete
  let Q := PlanarPoissonSample.borelWindowCountVectorLaw U
  let T (x : MarkedPoissonSample.State) := fun i ↦ MarkedPoissonSample.spectralWindowCount (U i) x
  let T₀ (x : PlanarPoissonSample.State) := fun i ↦ PlanarPoissonSample.borelWindowCount (U i) x
  have hT : Measurable T := Measurable.of_eval (fun i ↦ MarkedPoissonSample.measurable_spectralWindowCount (hU i))
  have hT₀ : Measurable T₀ := Measurable.of_eval (fun i ↦ PlanarPoissonSample.measurable_borelWindowCount (hU i))
  have hMapQ : MarkedPoissonSample.law.map T = Q := by
    change MarkedPoissonSample.law.map (T₀ ∘ MarkedPoissonSample.forgetLocations) = Q
    rw [← Measure.map_map hT₀ MarkedPoissonSample.measurable_forgetLocations,
      MarkedPoissonSample.map_law_forgetLocations]
    rfl
  have hQ : 0 < Q.real C := by
    rw [← hMapQ, map_measureReal_apply hT hC]
    change 0 < MarkedPoissonSample.law.real {x | MarkedPoissonSample.spectralWindowCount D x = m}
    rw [MarkedPoissonSample.real_spectralWindowCountEvent hD hDb]
    exact poissonMeasure_real_singleton_pos m hArea
  have hBin : (cond Q C).map F = binomial m (MarkedPoissonSample.windowCountAreaRatio hBD hArea) := by
    rw [← cond_map_of_measurePreserving ⟨hT, hMapQ⟩ hC, Measure.map_map hF hT]
    exact MarkedPoissonSample.map_cond_spectralWindowCount_eq_binomial hBD hB hD hDb hArea m
  let P n z := scaledBandWindowCountVectorLaw (M (W n) (L n)) (s n z) z U
  let R n z (A : BandMatrix (W n) (L n)) := fun i ↦ scaledBandWindowCount (s n z) z (U i) A
  have hR n z : Measurable (R n z) := measurable_scaledBandWindowCountVector (s n z) z hU
  have hMass n z : (P n z).real C = (M (W n) (L n)).real (E n z) := by
    change ((M (W n) (L n)).map (R n z)).real C = _
    rw [map_measureReal_apply (hR n z) hC]
    rfl
  have hLive n z : (cond (P n z) C).map F =
      (cond (M (W n) (L n)) (E n z)).map (scaledBandWindowCount (s n z) z B) := by
    have hM : MeasurePreserving (R n z) (M (W n) (L n)) (P n z) := ⟨hR n z, rfl⟩
    rw [← cond_map_of_measurePreserving hM hC, Measure.map_map hF (hR n z)]
    rfl
  obtain ⟨hPos, hTendsto⟩ := hVar δ hδ hδ' W L hW hL hN hScale 2 U hU hUb C hQ ℕ F
  change (∀ᶠ n in atTop, ∀ z ∈ bulk δ, 0 < (P n z).real C) at hPos
  change TendstoUniformlyOn (fun n (p : ℂ × Set ℕ) ↦ ((cond (P n p.1) C).map F).real p.2)
    (fun p ↦ ((cond Q C).map F).real p.2) atTop (bulk δ ×ˢ univ) at hTendsto
  exact ⟨by simpa only [hMass] using hPos, by simpa only [hLive, hBin] using hTendsto⟩

end NHBandPoisson
