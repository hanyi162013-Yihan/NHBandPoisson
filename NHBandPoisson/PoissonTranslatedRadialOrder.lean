module

public import NHBandPoisson.PoissonTranslatedRadialDistinctness
public import NHBandPoisson.EscapingSequenceRanks
public import NHBandPoisson.PlanarVagueTranslation

/-! Reordering an anchor sample about a nearby center is measurable and
enumerates precisely the atoms of the translated configuration. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

def translatedRadialSpectralPoint (a : ℂ) (x : State) (q : ℕ) : ℂ :=
  let s (j : ℕ) := dist (radialSpectralPoint x j) a
  radialSpectralPoint x (escapingSequenceRankLabel s q) - a

theorem measurable_translatedRadialSpectralPoint (a : ℂ) (q : ℕ) :
    Measurable (fun x ↦ translatedRadialSpectralPoint a x q) := by
  let S (x : State) (i : ℕ) := dist (radialSpectralPoint x i) a
  have hS : Measurable S := measurable_pi_iff.mpr fun i ↦ (measurable_radialSpectralPoint i).dist measurable_const
  let F (p : ℕ × State) := radialSpectralPoint p.2 p.1
  have hF : Measurable F := measurable_from_prod_countable_right measurable_radialSpectralPoint
  exact (hF.comp (((measurable_escapingSequenceRankLabel q).comp hS).prodMk measurable_id)).sub_const a

theorem ae_translatedRadialSpectralPoint_order_and_atoms (a : ℂ) :
    ∀ᵐ x ∂law, StrictMono (fun q ↦ ‖translatedRadialSpectralPoint a x q‖) ∧
      (PlanarVagueMeasure.translate a (configuration x)).measure =
        Measure.sum (fun q ↦ Measure.dirac (translatedRadialSpectralPoint a x q)) := by
  filter_upwards [ae_atoms_eq_sum_radialSpectralPoint, ae_distinct_radialSpectralPoint_distances a,
    ae_tendsto_radialSpectralPoint_dist_atTop a] with x hAtoms hI hT
  let s (i : ℕ) := dist (radialSpectralPoint x i) a
  let R := escapingSequenceRank s
  let L := escapingSequenceRankLabel s
  have hR q : R (L q) = q := escapingSequenceRank_rankLabel hT hI q
  have hL : Bijective L := by
    refine ⟨fun _ _ h ↦ (hR _).symm.trans ((congrArg R h).trans (hR _)), ?_⟩
    exact fun i ↦ ⟨R i, (escapingSequenceRank_injective hT hI) (hR (R i))⟩
  refine ⟨?_, ?_⟩
  · intro p q hpq
    change ‖radialSpectralPoint x (L p) - a‖ < ‖radialSpectralPoint x (L q) - a‖
    rw [← dist_eq_norm, ← dist_eq_norm]
    change s (L p) < s (L q)
    rcases lt_trichotomy (s (L p)) (s (L q)) with h | h | h
    · exact h
    · exact (hpq.ne ((hL.1 (hI h)))).elim
    · have hLt := escapingSequenceRank_lt_of_lt hT h
      change R (L q) < R (L p) at hLt
      rw [hR, hR] at hLt
      exact (lt_asymm hpq hLt).elim
  · let T (z : ℂ) := z - a
    have hM : Measurable T := measurable_id.sub_const a
    change (atoms x).map T = _
    rw [hAtoms, Measure.map_sum hM.aemeasurable]
    simp_rw [Measure.map_dirac' hM]
    ext B hB
    rw [Measure.sum_apply _ hB, Measure.sum_apply _ hB]
    exact ((Equiv.ofBijective L hL).tsum_eq (fun i ↦ Measure.dirac (T (radialSpectralPoint x i)) B)).symm

end NHBandPoisson.PlanarPoissonSample
