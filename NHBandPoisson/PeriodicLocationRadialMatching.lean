module

public import NHBandPoisson.FiniteRadialRankMatching
public import NHBandPoisson.PeriodicLocationSharedMatching

/-! Match eigenlines and Poisson atoms in the order of their
unfolded distances from the spectral center. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric Set Function
open scoped Topology

namespace NHBandPoisson

def spectralWindowRadius {I : Type*} {p : I → ℂ × ℝ} {B : Set ℂ}
    (i : SpectralWindowLabels p B) : ℝ :=
  ‖(spectralWindowPoint i).1‖

theorem MarkedPoissonSample.injective_spectralWindowRadius_of_distinct_norms
    (k : ℕ) (x : State) (B : Set ℂ)
    (hNorm : Injective (fun i : ℕ × ℕ ↦ ‖((x i.1).2 i.2).1.val‖)) :
    Injective (spectralWindowRadius (p := annularLocationPoints k x) (B := B)) := by
  intro i j h
  apply Subtype.ext
  rcases i with ⟨⟨m, i⟩, hi⟩
  rcases j with ⟨⟨n, j⟩, hj⟩
  have he : (m.val, i.val) = (n.val, j.val) := hNorm h
  have hm : m = n := Fin.ext (congrArg Prod.fst he)
  subst n
  have hj' : i = j := Fin.ext (congrArg Prod.snd he)
  subst j
  rfl

def MarkedWindowMatchesInRadialOrderWithin {W L : ℕ} (r : ℝ) (k : ℕ) (B : Set ℂ)
    (s : ℝ) (z : ℂ) (A : BandMatrix W L) (x : MarkedPoissonSample.State) : Prop :=
  ∃ e : RightSpectralWindowLabels s z A B ≃
      SpectralWindowLabels (MarkedPoissonSample.annularLocationPoints k x) B,
    ∃ f : ∀ (maximizer b : Bool), RightSpectralWindowLabels s z A B ≃
        SpectralWindowLabels (periodicLocationPoints maximizer b s z A) B,
      ∀ i maximizer b,
        (spectralWindowPoint i).1 = (spectralWindowPoint (f maximizer b i)).1 ∧
          dist (spectralWindowPoint (f maximizer b i)) (spectralWindowPoint (e i)) ≤ r ∧
          finiteStrictRank spectralWindowRadius (f maximizer b i) =
            finiteStrictRank spectralWindowRadius (e i)

theorem MarkedWindowMatchesInRadialOrderWithin.mono {W L : ℕ} {r R : ℝ} (h : r ≤ R)
    {k : ℕ} {B : Set ℂ} {s : ℝ} {z : ℂ} {A : BandMatrix W L} {x : MarkedPoissonSample.State}
    (hMatch : MarkedWindowMatchesInRadialOrderWithin r k B s z A x) :
    MarkedWindowMatchesInRadialOrderWithin R k B s z A x := by
  obtain ⟨e, f, hf⟩ := hMatch
  exact ⟨e, f, fun i m b ↦ ⟨(hf i m b).1, (hf i m b).2.1.trans h, (hf i m b).2.2⟩⟩

theorem markedWindowMatchesInRadialOrderWithin_of_orderGap {W L : ℕ} {r d : ℝ}
    (hrd : 2 * r < d) (k : ℕ) (B : Set ℂ) (s : ℝ) (z : ℂ) (A : BandMatrix W L)
    (x : MarkedPoissonSample.State)
    (hQ : Injective (spectralWindowRadius (p := MarkedPoissonSample.annularLocationPoints k x) (B := B)))
    (hGap : ∀ i j : SpectralWindowLabels (MarkedPoissonSample.annularLocationPoints k x) B,
      spectralWindowRadius i < spectralWindowRadius j →
        d ≤ spectralWindowRadius j - spectralWindowRadius i)
    (hMatch : MarkedWindowMatchesTogetherWithin r k B s z A x) :
    MarkedWindowMatchesInRadialOrderWithin r k B s z A x := by
  obtain ⟨e, f, hf⟩ := hMatch
  refine ⟨e, f, fun i m b ↦ ⟨(hf i m b).1, (hf i m b).2, ?_⟩⟩
  let g := (f m b).symm.trans e
  have hNear (j : SpectralWindowLabels (periodicLocationPoints m b s z A) B) :
      |spectralWindowRadius j - spectralWindowRadius (g j)| ≤ r := by
    have h := (hf ((f m b).symm j) m b).2
    rw [Equiv.apply_symm_apply] at h
    have hSpec := (le_max_left _ _).trans h
    exact (abs_norm_sub_norm_le _ _).trans (by simpa only [g, Equiv.trans_apply, dist_eq_norm] using hSpec)
  have hRank := finiteStrictRank_eq_of_close_match spectralWindowRadius spectralWindowRadius g hQ hrd hGap
    hNear (f m b i)
  simpa only [g, Equiv.trans_apply, Equiv.symm_apply_apply] using hRank

def BulkPeriodicWholeLocationRadialMatching : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) → Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) →
      ∀ B : ℕ → Set ℂ, (∀ i, MeasurableSet (B i)) → (∀ i, Bornology.IsBounded (B i)) →
        ∀ k : ℕ → ℕ, (∀ i, B i ⊆ ball (0 : ℂ) (k i)) →
          let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
          ∃ P : Measure (WholeLocationCouplingSpace W L),
            P.map (fun p ↦ p.1.1) = MarkedPoissonSample.law ∧
              (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
              ∀ᵐ p ∂P, Tendsto (fun n ↦ periodicLocationPair (s n) (z n) (p.2 n))
                atTop (𝓝 (markedPoissonLocationPair p.1.1)) ∧
                ∀ i : ℕ, ∀ r > 0, ∀ᶠ n in atTop,
                  MarkedWindowMatchesInRadialOrderWithin r (k i) (B i) (s n) (z n) (p.2 n) p.1.1

theorem bulkPeriodicWholeLocationRadialMatching_of_sharedMatching
    (hCoupling : BulkPeriodicWholeLocationSharedMatching) : BulkPeriodicWholeLocationRadialMatching := by
  intro δ hδ hδ' W L hW hL hN hScale z hz B hB hBb k hK s
  obtain ⟨P, hTarget, hMatrix, hAlmost⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale z hz B hB hBb k hK
  refine ⟨P, hTarget, hMatrix, ?_⟩
  have hProj : Measurable (fun p : WholeLocationCouplingSpace W L ↦ p.1.1) :=
    measurable_fst.comp measurable_fst
  have hNorm := ae_of_ae_map hProj.aemeasurable
    (hTarget.symm ▸ MarkedPoissonSample.ae_distinct_label_norms)
  filter_upwards [hAlmost, hNorm] with p hp hNrm
  refine ⟨hp.1, fun i R hR ↦ ?_⟩
  have hInject := MarkedPoissonSample.injective_spectralWindowRadius_of_distinct_norms
    (k i) p.1.1 (B i) hNrm
  obtain ⟨d, hd, hGap⟩ := exists_pos_gap_of_finite_scores
    (spectralWindowRadius (p := MarkedPoissonSample.annularLocationPoints (k i) p.1.1) (B := B i))
  let r := min R (d / 3)
  have hr : 0 < r := lt_min hR (by positivity)
  have hrd : 2 * r < d := by
    have h := min_le_right R (d / 3)
    linarith only [h, hd]
  filter_upwards [hp.2 i r hr] with n hM
  exact (markedWindowMatchesInRadialOrderWithin_of_orderGap hrd (k i) (B i) (s n) (z n)
    (p.2 n) p.1.1 hInject hGap hM).mono (min_le_left _ _)

end NHBandPoisson
