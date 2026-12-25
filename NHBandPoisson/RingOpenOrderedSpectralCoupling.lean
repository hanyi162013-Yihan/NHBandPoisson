module

public import NHBandPoisson.RingOpenPoissonJointMatching
public import NHBandPoisson.PoissonRadialReadoutFromMatching
public import NHBandPoisson.PeriodicOrderedSpectralGeometry

/-! On the original wraparound deletion coupling, both ordered spectra
converge coordinatewise to the same radially ordered Poisson spectrum. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def rankedUnfoldedBandSpectrum {W L : ℕ} (s : ℝ) (z : ℂ) (A : BandMatrix W L) (q : ℕ) : ℂ :=
  let f (j : Fin (Fintype.card (Site W L))) := (s : ℂ) * (orderedEigenvalues A j - z)
  finiteRankedReadout (fun j ↦ ‖f j‖) f 0 q

theorem measurable_rankedUnfoldedBandSpectrum {W L : ℕ} (s : ℝ) (z : ℂ) :
    Measurable (rankedUnfoldedBandSpectrum (W := W) (L := L) s z) := by
  let f (A : BandMatrix W L) (j : Fin (Fintype.card (Site W L))) :=
    (s : ℂ) * (orderedEigenvalues A j - z)
  have hf : Measurable f := measurable_unfoldedRingEigenvalues s z
  have hE j := (measurable_pi_apply j).comp hf
  exact measurable_pi_iff.mpr fun q ↦
    measurable_finiteRankedReadout _ (fun j ↦ (hE j).norm) _ hE 0 q

theorem periodicOrderedSpectralGeometry_apply_eq_rankedUnfoldedBandSpectrum
    {W L : ℕ} [NeZero L] [NeZero (Fintype.card (Site W L))]
    (s : ℝ) (z : ℂ) (A : BandMatrix W L) {q : ℕ} (hq : q < Fintype.card (Site W L)) :
    periodicOrderedSpectralGeometry s z A q = rankedUnfoldedBandSpectrum s z A q := by
  unfold periodicOrderedSpectralGeometry
  rw [rankIndexWithFallback_val_eq hq]
  unfold periodicNearestMarkedPoint nearestFiniteMarkedPoint rankedUnfoldedBandSpectrum finiteRankedReadout
  let f (j : Fin (Fintype.card (Site W L))) := (s : ℂ) * (orderedEigenvalues A j - z)
  have hF (j : Fin (Fintype.card (Site W L))) : (periodicLocationPoints false false s z A j).1 = f j := rfl
  simp only [hF]
  cases finiteRankedLabel (fun j ↦ ‖f j‖) q <;> simp [hF, f]

def BulkRingOpenOrderedSpectralCoupling : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) →
    Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) →
      let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      ∃ P : Measure ((PlanarPoissonSample.State × ℝ) × (∀ n, BandMatrix (W n) (L n))),
        P.map Prod.fst = PlanarPoissonSample.law.prod openUnitUniform ∧
          (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
          ∀ᵐ p ∂P, ∀ b : Bool,
            Tendsto (fun n ↦ rankedUnfoldedBandSpectrum (s n) (z n) (cutPairView (p.2 n) b)) atTop
              (𝓝 (PlanarPoissonSample.radialSpectralPoint p.1.1))

set_option maxHeartbeats 6800000 in
theorem bulkRingOpenOrderedSpectralCoupling_of_matching (hMatch : BulkRingOpenPoissonJointMatching) :
    BulkRingOpenOrderedSpectralCoupling := by
  intro δ hδ hδ' W L hW hL hN hScale z hz s
  obtain ⟨d, hd, P, hTarget, hSource, hClose⟩ := hMatch δ hδ hδ' W L hW hL hN hScale z hz
  let A := ((PlanarPoissonSample.State × ℝ) × (∀ n, BandMatrix (W n) (L n)))
  let T (p : A) := p.1.1
  have hT : MeasurePreserving T P PlanarPoissonSample.law := by
    refine ⟨measurable_fst.comp measurable_fst, ?_⟩
    change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst, hTarget, Measure.map_fst_prod, measure_univ, one_smul]
  have hRad : ∀ᵐ p ∂P, StrictMono (fun q ↦ ‖PlanarPoissonSample.radialSpectralPoint (T p) q‖) :=
    hT.quasiMeasurePreserving.ae (PlanarPoissonSample.ae_radialLabel_strictMono_and_range.mono fun _ h ↦ h.1)
  have hAtoms := hT.quasiMeasurePreserving.ae PlanarPoissonSample.ae_atoms_eq_sum_radialSpectralPoint
  have hEps : Tendsto (fun n ↦ (1 / 2 : ℝ) ^ d n) atTop (𝓝 0) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).comp hd)
  have hSize : Tendsto (fun n ↦ d n + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp hd
  refine ⟨P, hTarget, hSource, ?_⟩
  filter_upwards [hRad, hAtoms, hClose] with p hpOrd hpAtoms hpMatch
  intro b
  exact PlanarPoissonSample.tendsto_finiteRankedReadout_of_matchesWithin_expandingBalls
    (fun n j ↦ (s n : ℂ) * (orderedEigenvalues (cutPairView (p.2 n) b) j - z n))
    (T p) hpOrd hpAtoms (fun n ↦ d n + 1) hSize (fun n ↦ (1 / 2 : ℝ) ^ d n) hEps
    (hpMatch.mono fun _ hn ↦ hn b)

end NHBandPoisson
