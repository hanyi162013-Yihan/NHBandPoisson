module

public import Mathlib.Data.Nat.Pairing
public import NHBandPoisson.CountableRareEventExtraction
public import NHBandPoisson.PeriodicBlockProfileMatching

/-! Along a further subsequence of any sequence of sizes, the full
block profiles converge almost surely in every prescribed window. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology Matrix

namespace NHBandPoisson

def BulkPhysicalBlockProfileCoupling : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) → Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) →
      ∀ B : ℕ → Set ℂ, (∀ i, MeasurableSet (B i)) → (∀ i, Bornology.IsBounded (B i)) →
        ∀ k : ℕ → ℕ, (∀ i, B i ⊆ ball (0 : ℂ) (k i)) →
          let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
          ∃ P : Measure (WholeLocationCouplingSpace W L),
            P.map (fun p ↦ p.1.1) = MarkedPoissonSample.law ∧
              (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
              (∀ᵐ p ∂P, Tendsto (fun n ↦ periodicLocationPair (s n) (z n) (p.2 n))
                atTop (𝓝 (markedPoissonLocationPair p.1.1))) ∧
              ∀ ψ : ℕ → ℕ, Tendsto ψ atTop atTop →
                ∃ φ : ℕ → ℕ, StrictMono φ ∧
                  ∀ᵐ p ∂P, ∀ i : ℕ, ∀ r > 0, ∀ᶠ n in atTop,
                    BlockProfileWindowMatchesWithin r (k i) (B i) (s (ψ (φ n)))
                      (z (ψ (φ n))) (p.2 (ψ (φ n))) p.1.1

theorem bulkPhysicalBlockProfileCoupling_of_sharedMatching_and_concentration
    (hMatch : BulkPeriodicWholeLocationSharedMatching) (hMass : BulkPeriodicBlockMassConcentration) :
    BulkPhysicalBlockProfileCoupling := by
  intro δ hδ hδ' W L hW hL hN hScale z hz B hB hBb k hK s
  obtain ⟨P, hPoisson, hMatrix, hAlmost⟩ :=
    hMatch δ hδ hδ' W L hW hL hN hScale z hz B hB hBb k hK
  have hP₀ : Measurable (fun p : WholeLocationCouplingSpace W L ↦ p.1.1) :=
    measurable_fst.comp measurable_fst
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hP₀.aemeasurable).mp (hPoisson.symm ▸ inferInstance)
  have hA (n : ℕ) : Measurable (fun p : WholeLocationCouplingSpace W L ↦ p.2 n) :=
    (measurable_pi_apply n).comp measurable_snd
  refine ⟨P, hPoisson, hMatrix, hAlmost.mono (fun _ h ↦ h.1), ?_⟩
  intro ψ hψ
  let d (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hPos (j : ℕ) : 0 < d j := by dsimp [d]; positivity
  let U (n i : ℕ) := ((fun w : ℂ ↦ (s n : ℂ) * (w - z n)) ⁻¹' B i)
  let D (n i j : ℕ) : Set (BandMatrix (W n) (L n)) :=
    {A | ¬periodicBlockMassConcentrates (U n i) (d j ^ 2) A}
  let E (c n : ℕ) : Set (WholeLocationCouplingSpace W L) :=
    (fun p ↦ p.2 (ψ n)) ⁻¹' D (ψ n) (Nat.unpair c).1 (Nat.unpair c).2
  have hE (c : ℕ) : Tendsto (fun n ↦ P.real (E c n)) atTop (𝓝 0) := by
    let i := (Nat.unpair c).1
    let j := (Nat.unpair c).2
    have h := hMass δ hδ hδ' W L hW hL hN hScale z hz (B i) (hB i) (hBb i)
      (d j ^ 2) (pow_pos (hPos j) 2)
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (h.comp hψ)
    refine Eventually.of_forall fun n ↦ ENNReal.toReal_mono (measure_ne_top (matrixLaw (W (ψ n)) (L (ψ n))) _) ?_
    have hLe := Measure.le_map_apply (μ := P) (hA (ψ n)).aemeasurable (D (ψ n) i j)
    rwa [hMatrix (ψ n)] at hLe
  obtain ⟨φ, hφ, hAvoid⟩ := exists_strictMono_ae_eventually_avoids_countable_events P E hE
  refine ⟨φ, hφ, ?_⟩
  have hSep : ∀ᵐ p ∂P, ∀ n, (p.2 n).charpoly.Separable ∧ (p.2 n)ᴴ.charpoly.Separable := by
    rw [ae_all_iff]
    intro n
    have he : ∀ᵐ A : BandMatrix (W n) (L n) ∂(P.map (fun p ↦ p.2 n)),
        A.charpoly.Separable ∧ Aᴴ.charpoly.Separable := by
      rw [hMatrix n]
      filter_upwards [ae_charpoly_separable (ℓ := L n) (hW n), ae_charpoly_adjoint_separable (W n) (L n) (hW n)]
        with A hS hT
      exact ⟨hS, hT⟩
    exact ae_of_ae_map (hA n).aemeasurable he
  filter_upwards [hAlmost, hAvoid, hSep] with p hp hAvoidP hSepP
  intro i r hr
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨j, hj⟩ := ((tendsto_order.mp hd).2 (r / 2) (by positivity)).exists
  have hApprox := (hψ.comp hφ.tendsto_atTop).eventually (hp.2 i (r / 2) (by positivity))
  filter_upwards [hApprox, hAvoidP (Nat.pair i j)] with n hn hGood
  let m := ψ (φ n)
  have hC : periodicBlockMassConcentrates (U m i) (d j ^ 2) (p.2 m) := by
    by_contra h
    apply hGood
    change p.2 m ∈ D m (Nat.unpair (Nat.pair i j)).1 (Nat.unpair (Nat.pair i j)).2
    rw [Nat.unpair_pair]
    exact h
  exact (blockProfileWindowMatchesWithin_of_concentration (hPos j).le (k i) (B i) (s m) (z m)
    (p.2 m) p.1.1 (hSepP m).1 (hSepP m).2 hC hn).mono (by linarith only [hj])

end NHBandPoisson
