module

public import NHBandPoisson.BlockProfileObservation
public import NHBandPoisson.PeriodicBlockProfileMatching
public import NHBandPoisson.PeriodicNearestMarkedPoints

/-! Radially ordered eigenvalues marked by their entire normalized
block-mass profiles. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Function
open scoped Topology Classical

namespace NHBandPoisson

abbrev OrderedBlockProfiles := ℕ → Bool → ℂ × BlockProfileMark

instance : BorelSpace OrderedBlockProfiles := by
  have : SecondCountableTopology (Bool → ℂ × BlockProfileMark) := inferInstance
  have : BorelSpace (Bool → ℂ × BlockProfileMark) := inferInstance
  infer_instance

def periodicNearestBlockProfile {W L : ℕ} (b : Bool) (s : ℝ) (z : ℂ) (A : BandMatrix W L)
    (r : ℕ) : ℂ × BlockProfileMark :=
  let p := periodicLocationPoints false b s z A
  finiteRankedReadout (fun j ↦ ‖(p j).1‖) (fun j ↦ ((p j).1, periodicProfileMark b A j))
    (0, blockDiracMark 0) r

theorem measurable_periodicNearestBlockProfile {W L : ℕ} (b : Bool) (s : ℝ) (z : ℂ) (r : ℕ) :
    Measurable (fun A : BandMatrix W L ↦ periodicNearestBlockProfile b s z A r) := by
  have hP (j : Fin (Fintype.card (Site W L))) :
      Measurable (fun A : BandMatrix W L ↦ (periodicLocationPoints false b s z A j).1) :=
    (measurable_fst.comp measurable_snd).comp
      ((measurable_pi_apply (b, j)).comp (measurable_periodicBarycenterAtoms s z))
  exact measurable_finiteRankedReadout _ (fun j ↦ continuous_norm.measurable.comp (hP j)) _
    (fun j ↦ (hP j).prodMk (measurable_periodicProfileMark b j)) (0, blockDiracMark 0) r

def periodicOrderedBlockProfiles {W L : ℕ} (s : ℝ) (z : ℂ) (A : BandMatrix W L) :
    OrderedBlockProfiles :=
  fun r b ↦ periodicNearestBlockProfile b s z A r

theorem measurable_periodicOrderedBlockProfiles {W L : ℕ} (s : ℝ) (z : ℂ) :
    Measurable (periodicOrderedBlockProfiles (W := W) (L := L) s z) :=
  Measurable.of_eval fun r ↦ Measurable.of_eval fun b ↦ measurable_periodicNearestBlockProfile b s z r

def poissonOrderedBlockProfiles (x : MarkedPoissonSample.State) : OrderedBlockProfiles :=
  fun r _ ↦ ((MarkedPoissonSample.nearestMarkedPoint x r).1,
    blockDiracMark (MarkedPoissonSample.nearestMarkedPoint x r).2)

theorem measurable_poissonOrderedBlockProfiles : Measurable poissonOrderedBlockProfiles :=
  Measurable.of_eval fun r ↦ Measurable.of_eval fun _ ↦
    (measurable_fst.prodMk (continuous_blockDiracMark.measurable.comp measurable_snd)).comp
      (MarkedPoissonSample.measurable_nearestMarkedPoint r)

theorem dist_periodicNearestBlockProfile_le_of_matching {W L : ℕ} {r d : ℝ} {k l : ℕ}
    (hrd : 2 * r < d) (s : ℝ) (z : ℂ) (A : BandMatrix W L) (x : MarkedPoissonSample.State)
    (hInj : Injective (spectralWindowRadius (p := MarkedPoissonSample.annularLocationPoints k x)
      (B := ball (0 : ℂ) k)))
    (hGap : ∀ i j : SpectralWindowLabels (MarkedPoissonSample.annularLocationPoints k x) (ball (0 : ℂ) k),
      spectralWindowRadius i < spectralWindowRadius j →
        d ≤ spectralWindowRadius j - spectralWindowRadius i)
    (j : SpectralWindowLabels (MarkedPoissonSample.annularLocationPoints k x) (ball (0 : ℂ) k))
    (hj : finiteStrictRank spectralWindowRadius j = l)
    (h : BlockProfileWindowMatchesWithin r k (ball (0 : ℂ) k) s z A x)
    (b : Bool) :
    dist (periodicNearestBlockProfile b s z A l)
      ((spectralWindowPoint j).1, blockDiracMark (spectralWindowPoint j).2) ≤ r := by
  let B := ball (0 : ℂ) k
  let p := periodicLocationPoints false b s z A
  obtain ⟨e, f, hf⟩ := h
  let g : SpectralWindowLabels p B ≃
      SpectralWindowLabels (MarkedPoissonSample.annularLocationPoints k x) B := (f b).symm.trans e
  have hNear (i : SpectralWindowLabels p B) :
      |spectralWindowRadius i - spectralWindowRadius (g i)| ≤ r := by
    have hSpec := (hf ((f b).symm i) b).2.1
    rw [Equiv.apply_symm_apply] at hSpec
    exact (abs_norm_sub_norm_le _ _).trans (by simpa only [g, Equiv.trans_apply, dist_eq_norm] using hSpec)
  have hStrict (i v : SpectralWindowLabels p B) (hLt : spectralWindowRadius (g i) < spectralWindowRadius (g v)) :
      spectralWindowRadius i < spectralWindowRadius v := by
    have hD := hGap _ _ hLt
    have hi := (abs_le.mp (hNear i)).2
    have hv := (abs_le.mp (hNear v)).1
    linarith only [hi, hv, hD, hrd]
  have hU : Injective (spectralWindowRadius (p := p) (B := B)) := by
    intro i v he
    rcases lt_trichotomy (spectralWindowRadius (g i)) (spectralWindowRadius (g v)) with hlt | hEq | hgt
    · exact ((hStrict i v hlt).ne he).elim
    · exact g.injective (hInj hEq)
    · exact ((hStrict v i hgt).ne he.symm).elim
  let i := g.symm j
  have hi : g i = j := g.apply_symm_apply j
  have hRank := finiteStrictRank_eq_of_close_match spectralWindowRadius spectralWindowRadius g hInj hrd hGap hNear i
  rw [hi, hj] at hRank
  have hTie := (finiteTieRank_eq_windowRank p i (fun _ hEq ↦ hU hEq)).trans hRank
  rw [periodicNearestBlockProfile, finiteRankedReadout_eq _ _ hTie]
  have hI : f b (e.symm j) = i := rfl
  have hSpec := (hf (e.symm j) b).2.1
  have hProf := (hf (e.symm j) b).2.2
  rw [hI, Equiv.apply_symm_apply] at hSpec hProf
  change dist ((spectralWindowPoint i).1, periodicProfileMark b A i.val)
    ((spectralWindowPoint j).1, blockDiracMark (spectralWindowPoint j).2) ≤ r
  rw [Prod.dist_eq, max_le_iff, dist_periodicProfileMark_dirac]
  exact ⟨hSpec, hProf⟩

theorem tendsto_periodicOrderedBlockProfiles_of_matching {I : Type*} {l : Filter I} {W L : I → ℕ}
    (A : (n : I) → BandMatrix (W n) (L n)) (s : I → ℝ) (z : I → ℂ) (x : MarkedPoissonSample.State)
    (hRank : ∀ r, PlanarPoissonSample.isRadialRankedLabel (MarkedPoissonSample.forgetLocations x) r
      (PlanarPoissonSample.radialLabel (MarkedPoissonSample.forgetLocations x) r))
    (hOrder : StrictMono (fun r ↦ ‖PlanarPoissonSample.radialSpectralPoint (MarkedPoissonSample.forgetLocations x) r‖))
    (hAtoms : PlanarPoissonSample.atoms (MarkedPoissonSample.forgetLocations x) =
      Measure.sum (fun r ↦ Measure.dirac (PlanarPoissonSample.radialSpectralPoint (MarkedPoissonSample.forgetLocations x) r)))
    (hNorm : Injective (fun i : ℕ × ℕ ↦ ‖((x i.1).2 i.2).1.val‖))
    (h : ∀ (k : ℕ) (r : ℝ), 0 < r → ∀ᶠ n in l,
      BlockProfileWindowMatchesWithin r k (ball (0 : ℂ) k) (s n) (z n) (A n) x) :
    Tendsto (fun n ↦ periodicOrderedBlockProfiles (s n) (z n) (A n)) l
      (𝓝 (poissonOrderedBlockProfiles x)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_pi_nhds.mpr
  intro b
  obtain ⟨k, hk⟩ := exists_nat_gt ‖(MarkedPoissonSample.nearestMarkedPoint x j).1‖
  obtain ⟨i, hi, hI⟩ := MarkedPoissonSample.exists_nearestWindowLabel_eq x k j hRank hOrder hAtoms hk
  have hInj := MarkedPoissonSample.injective_spectralWindowRadius_of_distinct_norms k x (ball (0 : ℂ) k) hNorm
  obtain ⟨d, hd, hGap⟩ := exists_pos_gap_of_finite_scores
    (spectralWindowRadius (p := MarkedPoissonSample.annularLocationPoints k x) (B := ball (0 : ℂ) k))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let r := min (ε / 2) (d / 3)
  have hr : 0 < r := lt_min (half_pos hε) (by positivity)
  have hrd : 2 * r < d := by
    have he := min_le_right (ε / 2) (d / 3)
    linarith only [he, hd]
  filter_upwards [h k r hr] with n hn
  have hDist := dist_periodicNearestBlockProfile_le_of_matching hrd (s n) (z n) (A n) x
    hInj hGap i hI hn b
  rw [hi] at hDist
  exact hDist.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))

end NHBandPoisson
