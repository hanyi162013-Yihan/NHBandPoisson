module

public import NHBandPoisson.CountableSeparatedAlmostSureSpectra
public import NHBandPoisson.RingOpenOrderedSpectralCoupling
public import NHBandPoisson.PoissonFamilyMatchingWithLabels
public import NHBandPoisson.SeparatedBandGridAndBorelLabels

/-! The ordered spectra and countably many prescribed Borel window counts
can be coupled jointly to independent Poisson samples at separated centers. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

universe u

abbrev SeparatedOrderedCountGeometry (C : Type*) := (C → ℕ → ℂ) × (C → ℕ → ℕ)

def separatedOrderedCountGeometry {C : Type*} {W L : ℕ}
    (s : ℝ) (v : C → ℂ) (B : C → ℕ → Set ℂ) (A : BandMatrix W L) : SeparatedOrderedCountGeometry C :=
  (fun c ↦ rankedUnfoldedBandSpectrum s (v c) A, fun c j ↦ scaledBandWindowCount s (v c) (B c j) A)

theorem measurable_separatedOrderedCountGeometry {C : Type*} {W L : ℕ}
    (s : ℝ) (v : C → ℂ) {B : C → ℕ → Set ℂ} (hB : ∀ c j, MeasurableSet (B c j)) :
    Measurable (separatedOrderedCountGeometry (W := W) (L := L) s v B) :=
  (measurable_pi_iff.mpr fun c ↦ measurable_rankedUnfoldedBandSpectrum s (v c)).prodMk
    (measurable_pi_iff.mpr fun c ↦ measurable_pi_iff.mpr fun j ↦ measurable_scaledBandWindowCount s (v c) (hB c j))

def separatedPoissonOrderedCountGeometry {C : Type*} (B : C → ℕ → Set ℂ)
    (x : C → PlanarPoissonSample.State) : SeparatedOrderedCountGeometry C :=
  (fun c ↦ PlanarPoissonSample.radialSpectralPoint (x c), fun c j ↦ PlanarPoissonSample.borelWindowCount (B c j) (x c))

theorem measurable_separatedPoissonOrderedCountGeometry {C : Type*} {B : C → ℕ → Set ℂ}
    (hB : ∀ c j, MeasurableSet (B c j)) :
    Measurable (separatedPoissonOrderedCountGeometry B) :=
  (measurable_pi_iff.mpr fun c ↦ measurable_pi_iff.mpr fun j ↦
    (PlanarPoissonSample.measurable_radialSpectralPoint j).comp (measurable_pi_apply c)).prodMk
    (measurable_pi_iff.mpr fun c ↦ measurable_pi_iff.mpr fun j ↦
      (PlanarPoissonSample.measurable_borelWindowCount (hB c j)).comp (measurable_pi_apply c))

def BulkSeparatedOrderedBorelCountCoupling (μ : ∀ W L : ℕ, Measure (BandMatrix W L)) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∀ W L : ℕ → ℕ, (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) →
      Tendsto (fun n ↦ W n * L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
      ∀ (C : Type u) [Countable C], ∀ (a : ℕ → C → ℂ) (R : ℕ → ℝ),
        (∀ n, 0 ≤ R n) → (∀ n c, ‖a n c‖ ≤ R n) →
        Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n * L n) (2 * R n + 1)) atTop (𝓝 0) →
        (∀ c c', c ≠ c' → Tendsto (fun n ↦ dist (a n c) (a n c')) atTop atTop) →
        ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) →
          ∀ (B : C → ℕ → Set ℂ), (∀ c j, MeasurableSet (B c j)) → (∀ c j, Bornology.IsBounded (B c j)) →
          let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
          let v n c := z n + a n c / (s n : ℂ)
          ∃ P : Measure (((C → PlanarPoissonSample.State) × ℝ) × (∀ n, BandMatrix (W n) (L n))),
            P.map (fun p ↦ p.1.1) = independentPlanarPoissonSampleLaw C ∧
            (∀ n, P.map (fun p ↦ p.2 n) = μ (W n) (L n)) ∧
            ∀ᵐ p ∂P, Tendsto (fun n ↦ separatedOrderedCountGeometry (s n) (v n) B (p.2 n))
              atTop (𝓝 (separatedPoissonOrderedCountGeometry B p.1.1))

set_option maxHeartbeats 10000000 in
theorem bulkSeparatedOrderedBorelCountCoupling_of_counts
    {μ : ∀ W L : ℕ, Measure (BandMatrix W L)} [∀ W L, IsProbabilityMeasure (μ W L)]
    (hCount : BulkTranslatedBorelWindowCountVariation.{u} μ)
    (hNull : ∀ W L : ℕ, 0 < W → 0 < L → ∀ s > 0, ∀ z : ℂ, ∀ B : Set ℂ,
      MeasurableSet B → volume B = 0 → ∀ᵐ A ∂μ W L, scaledBandWindowCount s z B A = 0)
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ c > 0, ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z) :
    BulkSeparatedOrderedBorelCountCoupling.{u} μ := by
  intro δ hδ hδ' W L hW hL hN hScale C _ a R hR hA hGrowth hSep z hz B hB hBb s v
  obtain ⟨b, hb, hDensity⟩ := hLower δ hδ hδ'
  have hν n : 0 < bulkMeanDensityLimit (W n) (z n) := hb.trans_le (hDensity (W n) (hW n) (z n) (hz n))
  have hW₀ n : 0 < W n := by have := hW n; omega
  have hL₀ n : 0 < L n := by have := hL n; omega
  have hs n : 0 < s n := Real.sqrt_pos_of_pos
    (mul_pos (by exact_mod_cast Nat.mul_pos (hW₀ n) (hL₀ n)) (hν n))
  obtain ⟨E, hE⟩ := exists_eventual_finset_exhaustion C
  let A n := BandMatrix (W n) (L n)
  let M n := μ (W n) (L n)
  let Y := C → PlanarPoissonSample.State
  let ν := independentPlanarPoissonSampleLaw C
  let X n (x : A n) c := fun j ↦ (s n : ℂ) * (orderedEigenvalues x j - v n c)
  have hX n c : Measurable (fun x ↦ X n x c) := measurable_unfoldedRingEigenvalues (s n) (v n c)
  have hXNull n c U hU hZero : ∀ᵐ x ∂M n, finitePointWindowCount (X n x c) U = 0 :=
    hNull (W n) (L n) (hW₀ n) (hL₀ n) (s n) (hs n) (v n c) U hU hZero
  let K j := E j → Fin j → ℕ
  let F j n (x : A n) (c : E j) (i : Fin j) := scaledBandWindowCount (s n) (v n c.val) (B c.val i.val) x
  let G j (y : Y) (c : E j) (i : Fin j) := PlanarPoissonSample.borelWindowCount (B c.val i.val) (y c.val)
  have hF j n : Measurable (F j n) := measurable_pi_iff.mpr fun c ↦ measurable_pi_iff.mpr fun i ↦
    measurable_scaledBandWindowCount _ _ (hB c.val i.val)
  have hG j : Measurable (G j) := measurable_pi_iff.mpr fun c ↦ measurable_pi_iff.mpr fun i ↦
    (PlanarPoissonSample.measurable_borelWindowCount (hB c.val i.val)).comp (measurable_pi_apply c.val)
  obtain ⟨d, hd, P, hP, hSource, hMatch⟩ := exists_fullSequencePoissonViewsMatching_withLabels_of_diskGridCounts
    (K := K) M ν (fun y c ↦ y c) measurable_pi_apply map_independentPlanarPoissonSampleLaw_eval E X hX hXNull
    F G hF hG (fun j k m _ ε hε ↦ eventually_recenteredBand_gridAndBorelLabels_variation hCount
      hδ hδ' W L hW hL hN hScale a R hR hA hGrowth hSep z hz hν (E j) k m
      (fun c (i : Fin j) ↦ hB c.val i.val) (fun c (i : Fin j) ↦ hBb c.val i.val) hε)
  let S := (Y × ℝ) × (∀ n, A n)
  let O (p : S) := p.1.1
  have hO : MeasurePreserving O P ν := by
    refine ⟨measurable_fst.comp measurable_fst, ?_⟩
    change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst, hP, Measure.map_fst_prod, measure_univ, one_smul]
  have hGood : ∀ᵐ p ∂P, ∀ c : C,
      StrictMono (fun q ↦ ‖PlanarPoissonSample.radialSpectralPoint (O p c) q‖) ∧
      PlanarPoissonSample.atoms (O p c) = Measure.sum
        (fun q : ℕ ↦ Measure.dirac (PlanarPoissonSample.radialSpectralPoint (O p c) q)) := by
    apply ae_all_iff.mpr
    intro c
    have hState : MeasurePreserving (fun y : Y ↦ y c) ν PlanarPoissonSample.law :=
      ⟨measurable_pi_apply c, map_independentPlanarPoissonSampleLaw_eval c⟩
    exact (hState.comp hO).quasiMeasurePreserving.ae
      ((PlanarPoissonSample.ae_radialLabel_strictMono_and_range.mono fun _ h ↦ h.1).and
        PlanarPoissonSample.ae_atoms_eq_sum_radialSpectralPoint)
  have hk : Tendsto (fun n ↦ d n + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp hd
  have hr : Tendsto (fun n ↦ (1 / 2 : ℝ) ^ d n) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hd
  refine ⟨P, hO.map_eq, hSource, ?_⟩
  filter_upwards [hMatch, hGood] with p hp hGoodP
  refine (tendsto_pi_nhds.mpr fun c ↦ ?_).prodMk_nhds (tendsto_pi_nhds.mpr fun c ↦ ?_)
  · apply PlanarPoissonSample.tendsto_finiteRankedReadout_of_matchesWithin_expandingBalls
      (fun n ↦ X n (p.2 n) c) (O p c) (hGoodP c).1 (hGoodP c).2 (fun n ↦ d n + 1) hk
      (fun n ↦ (1 / 2 : ℝ) ^ d n) hr
    filter_upwards [hp, hd.eventually (hE c)] with n hn hc
    exact hn.2 ⟨c, hc⟩
  · apply tendsto_pi_nhds.mpr
    intro j
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hp, hd.eventually (hE c), hd.eventually_gt_atTop j] with n hn hc hj
    exact (congrFun (congrFun hn.1 ⟨c, hc⟩) ⟨j, hj⟩).symm

end NHBandPoisson
