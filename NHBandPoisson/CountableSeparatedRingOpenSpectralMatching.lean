module

public import NHBandPoisson.SeparatedOneCutGridCountVariation
public import NHBandPoisson.CountableSeparatedAlmostSureSpectra

/-! On the original wraparound deletion coupling, expanding windows at
each separating center match the same independent Poisson sample. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal

namespace NHBandPoisson

universe u

def BulkCountableSeparatedRingOpenSpectralMatching : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 →
    ∀ W L : ℕ → ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∀ (C : Type u) [Countable C],∀ (a : ℕ → C → ℂ) (R : ℕ → ℝ),
        (∀ n,0≤R n) → (∀ n c,‖a n c‖≤R n) →
        Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (2*R n+1)) atTop (𝓝 0) →
        (∀ c c',c≠c' → Tendsto (fun n ↦ dist (a n c) (a n c')) atTop atTop) →
        ∀ z : ℕ → ℂ,(∀ n,z n∈bulk δ) →
          let s (n : ℕ) := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
          let v (n : ℕ) (c : C) := z n+a n c/(s n:ℂ)
          ∃ E : ℕ → Finset C, (∀ c, ∀ᶠ j in atTop, c ∈ E j) ∧
            ∃ d : ℕ → ℕ, Tendsto d atTop atTop ∧
              ∃ P : Measure (((C → PlanarPoissonSample.State) × ℝ) × (∀ n, BandMatrix (W n) (L n))),
                P.map Prod.fst = (independentPlanarPoissonSampleLaw C).prod openUnitUniform ∧
                (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
                ∀ᵐ p ∂P, ∀ᶠ n in atTop, ∀ c : pairedCenterIndices (E (d n)),
                  let k := d n + 1
                  let U := ball (0 : ℂ) (k : ℝ)
                  FinitePlanarPoisson.MatchesWithin ((1 / 2 : ℝ) ^ d n)
                    (FinitePlanarPoisson.windowState U (fun j ↦
                      (s n : ℂ) * (orderedEigenvalues (cutPairView (p.2 n) c.val.2) j - v n c.val.1)))
                    (PlanarPoissonSample.boundedWindowState k U (p.1.1 c.val.1))

set_option maxHeartbeats 2500000 in
theorem bulkCountableSeparatedRingOpenSpectralMatching_of_counts
    (hCount : BulkTranslatedBorelWindowCountVariation.{u} matrixLaw)
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkCountableSeparatedRingOpenSpectralMatching.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale C _ a R hR hA hGrowth hSep z hz s v
  obtain ⟨c,hc,hCν⟩ := hLower δ hδ hδ'
  have hν n : 0<bulkMeanDensityLimit (W n) (z n) := hc.trans_le (hCν _ (hW n) _ (hz n))
  have hW₀ n : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hL₀ n : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hs n : 0<s n := Real.sqrt_pos_of_pos
    (mul_pos (by exact_mod_cast Nat.mul_pos (hW₀ n) (hL₀ n)) (hν n))
  obtain ⟨E,hE⟩ := exists_eventual_finset_exhaustion C
  let active j := pairedCenterIndices (E j)
  let X (n : ℕ) (A : BandMatrix (W n) (L n)) (d : C×Bool) := fun j ↦
    (s n:ℂ)*(orderedEigenvalues (cutPairView A d.2) j-v n d.1)
  let M n := matrixLaw (W n) (L n)
  let ν := independentPlanarPoissonSampleLaw C
  let target (q : C → PlanarPoissonSample.State) (d : C×Bool) := q d.1
  have hCut n := measurePreserving_cutPeriodicWrap (W n) (L n)
  have hX n d : Measurable (fun A ↦ X n A d) :=
    (measurable_unfoldedRingEigenvalues (s n) (v n d.1)).comp (measurable_cutPairView _ _ d.2)
  have hNull n (d : C×Bool) B (hB : MeasurableSet B) (hB₀ : volume B=0) :
      ∀ᵐ A ∂M n,finitePointWindowCount (X n A d) B=0 := by
    rcases d with ⟨i,b⟩
    cases b
    · exact ae_scaledRingWindowCount_eq_zero_of_null (hW₀ n) (hL₀ n) (hs n) (v n i) hB hB₀
    · change ∀ᵐ A ∂M n,scaledBandWindowCount (s n) (v n i) B (cutPeriodicWrap A)=0
      exact ae_of_ae_map (hCut n).measurable.aemeasurable
        ((hCut n).map_eq.symm ▸ ae_scaledOpenWindowCount_eq_zero_of_null
          (hW₀ n) (hL₀ n) (hs n) (v n i) hB hB₀)
  obtain ⟨d,hd,P,hP,hMatrix,hMatch⟩ := exists_fullSequencePoissonViewsMatching_of_diskGridCounts
    M ν target (fun p ↦ measurable_pi_apply p.1) (fun p ↦ map_independentPlanarPoissonSampleLaw_eval p.1)
    active X hX hNull (fun j k m _ ε hε ↦ eventually_recenteredOneCut_diskGridCounts_variation
      hCount hLower hδ hδ' W L hW hL hN hScale a R hR hA hGrowth hSep z hz (E j) k m hε)
  exact ⟨E, hE, d, hd, P, hP, hMatrix, hMatch⟩

end NHBandPoisson
