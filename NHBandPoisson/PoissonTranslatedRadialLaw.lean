module

public import NHBandPoisson.ExactObservationCoupling
public import NHBandPoisson.PoissonTranslatedRadialOrder
public import NHBandPoisson.FiniteRankedReadoutVagueLimit
public import NHBandPoisson.PoissonOrderedPlanePrefixDensity

/-! An individual translated radial sequence has the same law as the
radial sequence at the origin. Their joint law within a cluster is still
the law of the several orderings of a shared sample. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Metric
open scoped ENNReal

namespace NHBandPoisson

theorem radialEnumeration_eq_of_same_measure {v w : ℕ → ℂ} {p : PlanarVagueMeasure}
    (hV : StrictMono (fun j ↦ ‖v j‖)) (hW : StrictMono (fun j ↦ ‖w j‖))
    (hAtomsV : p.measure = Measure.sum (fun j ↦ Measure.dirac (v j)))
    (hAtomsW : p.measure = Measure.sum (fun j ↦ Measure.dirac (w j))) :
    v = w := by
  funext q
  have hMem : v q ∈ range w := by
    by_contra h
    have hZero : p.measure {v q} = 0 := by
      rw [hAtomsW, Measure.sum_apply _ (measurableSet_singleton _)]
      have hTerm (j : ℕ) : Measure.dirac (w j) ({v q} : Set ℂ) = 0 := by
        rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
        exact indicator_of_notMem (fun hj ↦ h ⟨j, mem_singleton_iff.mp hj⟩) _
      simp only [hTerm, tsum_zero]
    have hAtom : Measure.dirac (v q) ≤ p.measure :=
      hAtomsV.symm ▸ Measure.le_sum (fun j : ℕ ↦ Measure.dirac (v j)) q
    have hOne : Measure.dirac (v q) ({v q} : Set ℂ) = 1 := Measure.dirac_apply_of_mem (mem_singleton _)
    have hp := hAtom ({v q} : Set ℂ)
    rw [hOne, hZero] at hp
    exact one_ne_zero (le_zero_iff.mp hp)
  obtain ⟨j, hj⟩ := hMem
  have hCountV : p.measure (ball 0 ‖v q‖) = q :=
    measure_ball_eq_card_prefix_of_enumeration hAtomsV (fun r ↦ hV.lt_iff_lt)
  have hCountW : p.measure (ball 0 ‖w j‖) = j :=
    measure_ball_eq_card_prefix_of_enumeration hAtomsW (fun r ↦ hW.lt_iff_lt)
  rw [hj, hCountV] at hCountW
  exact hj.symm.trans (congrArg w (by exact_mod_cast hCountW.symm))

namespace PlanarPoissonSample

set_option maxHeartbeats 8000000 in
theorem map_law_translatedRadialSpectralPoint (a : ℂ) :
    law.map (translatedRadialSpectralPoint a) = law.map radialSpectralPoint := by
  let F (x : State) := PlanarVagueMeasure.translate a (configuration x)
  have hF : Measurable F := (PlanarVagueMeasure.continuous_translate_fixed a).measurable.comp
    continuous_configuration.measurable
  have hG : Measurable configuration := continuous_configuration.measurable
  have hEq : law.map F = law.map configuration := by
    change law.map (PlanarVagueMeasure.translate a ∘ configuration) = _
    rw [← Measure.map_map (PlanarVagueMeasure.continuous_translate_fixed a).measurable hG]
    exact congrArg (fun p : ProbabilityMeasure PlanarVagueMeasure ↦ (p : Measure PlanarVagueMeasure))
      (unitPlanarPoissonLaw_map_translate a)
  obtain ⟨P, hSource, hTarget, hAS⟩ := exists_exactObservationCoupling law law hF hG hEq
  have hS : MeasurePreserving Prod.fst P law := ⟨measurable_fst, hSource⟩
  have hT : MeasurePreserving Prod.snd P law := ⟨measurable_snd, hTarget⟩
  have hOrder : ∀ᵐ p ∂P, translatedRadialSpectralPoint a p.1 = radialSpectralPoint p.2 := by
    filter_upwards [hAS, hS.quasiMeasurePreserving.ae (ae_translatedRadialSpectralPoint_order_and_atoms a),
      hT.quasiMeasurePreserving.ae ae_radialLabel_strictMono_and_range,
      hT.quasiMeasurePreserving.ae ae_atoms_eq_sum_radialSpectralPoint] with p hConf hp hq hAtoms
    have hEqMeasure : (F p.1).measure = Measure.sum (fun j ↦ Measure.dirac (radialSpectralPoint p.2 j)) := by
      rw [hConf]
      exact hAtoms
    exact radialEnumeration_eq_of_same_measure hp.1 hq.1 hp.2 hEqMeasure
  have hU : Measurable (translatedRadialSpectralPoint a) :=
    measurable_pi_iff.mpr (measurable_translatedRadialSpectralPoint a)
  have hV : Measurable radialSpectralPoint := measurable_pi_iff.mpr measurable_radialSpectralPoint
  calc
    _ = P.map (translatedRadialSpectralPoint a ∘ Prod.fst) := by rw [← Measure.map_map hU measurable_fst, hSource]
    _ = P.map (radialSpectralPoint ∘ Prod.snd) := Measure.map_congr hOrder
    _ = _ := by rw [← Measure.map_map hV measurable_snd, hTarget]

theorem map_law_translatedRadialSpectralPoint_prefix_density (a : ℂ) (k : ℕ) :
    law.map (fun x (j : Fin (k + 1)) ↦ translatedRadialSpectralPoint a x j.val) =
      (volume : Measure (Fin (k + 1) → ℂ)).withDensity orderedPlanarPrefixDensity := by
  let P (f : ℕ → ℂ) (j : Fin (k + 1)) := f j.val
  have hP : Measurable P := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val
  have hU : Measurable (translatedRadialSpectralPoint a) :=
    measurable_pi_iff.mpr (measurable_translatedRadialSpectralPoint a)
  have hV : Measurable radialSpectralPoint := measurable_pi_iff.mpr measurable_radialSpectralPoint
  change law.map (P ∘ translatedRadialSpectralPoint a) = _
  rw [← Measure.map_map hP hU, map_law_translatedRadialSpectralPoint, Measure.map_map hP hV]
  exact map_law_radialSpectralPoint_prefix_density k

end NHBandPoisson.PlanarPoissonSample
