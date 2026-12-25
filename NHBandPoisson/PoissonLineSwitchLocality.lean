module

public import NHBandPoisson.PoissonLineSwitchUnbounded
public import NHBandPoisson.PoissonSwitchWindowEmbedding
public import NHBandPoisson.SegmentWinnerEmbedding

/-! The switch measure on a real interval is determined by atoms in a
bounded disk whenever the left endpoint has a nearby atom. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric ProbabilityTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

def finiteLocalLineSwitchMeasure (a r : ℝ) (q : FinitePlanarPoisson.State) : Measure ℝ :=
  (lineSwitchCountingMeasure (fun i : Fin q.1 ↦ q.2 i.val)).restrict (Ioo a (a+r))

theorem measurable_restrict_measure {Y : Type*} [MeasurableSpace Y] {B : Set Y}
    (hB : MeasurableSet B) : Measurable (fun M : Measure Y ↦ M.restrict B) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  simp_rw [Measure.restrict_apply hS]
  exact Measure.measurable_coe (hS.inter hB)

theorem measurable_restrict_real_measure {B : Set ℝ} (hB : MeasurableSet B) :
    Measurable (fun M : Measure ℝ ↦ M.restrict B) :=
  measurable_restrict_measure hB

theorem measurable_finiteLocalLineSwitchMeasure (a r : ℝ) :
    Measurable (finiteLocalLineSwitchMeasure a r) := by
  apply measurable_from_prod_countable_right
  intro m
  exact (measurable_restrict_real_measure measurableSet_Ioo).comp
    (measurable_lineSwitchCountingMeasure (fun i : Fin m ↦ measurable_pi_apply i.val))

namespace PlanarPoissonSample

def poissonLocalLineSwitchMeasure (a r : ℝ) (p : State) : Measure ℝ :=
  (poissonLineSwitchObservation p).measure.restrict (Ioo a (a+r))

theorem measurable_poissonLocalLineSwitchMeasure (a r : ℝ) :
    Measurable (poissonLocalLineSwitchMeasure a r) :=
  (measurable_restrict_real_measure measurableSet_Ioo).comp
    (LocallyFiniteBorelObservation.measurable_measure.comp measurable_poissonLineSwitchObservation)

set_option maxHeartbeats 12000000 in
theorem localLineSwitchMeasure_eq_of_restricted_disk (p : State) (q : FinitePlanarPoisson.State)
    (a r ρ : ℝ) (hr : 0 ≤ r)
    (h0 : Injective (fun j ↦ dist (radialSpectralPoint p j) (0 : ℂ)))
    (hA : atoms p = Measure.sum (fun j ↦ Measure.dirac (radialSpectralPoint p j)))
    (hO : (poissonLineSwitchObservation p).measure = Measure.count.restrict (nearestTieTimes (radialSpectralPoint p)))
    (hLocal : (FinitePlanarPoisson.configuration q).measure = (atoms p).restrict (ball (a : ℂ) (ρ+2*r)))
    (hHit : ∃ j, dist (radialSpectralPoint p j) (a : ℂ) < ρ) :
    poissonLocalLineSwitchMeasure a r p = finiteLocalLineSwitchMeasure a r q := by
  let X := radialSpectralPoint p
  let V (j : Fin q.1) := q.2 j.val
  have hX : Injective X := fun _ _ h ↦ h0 (congrArg (fun z : ℂ ↦ dist z 0) h)
  obtain ⟨f,j₀,hFV,hFar⟩ := exists_switchWindowEmbedding_of_restrictedDisk p q a r ρ hr hX hA hLocal hHit
  let U (i : ℕ) := X i-(a : ℂ)
  have hTie : nearestTieTimes X ∩ Ioo a (a+r) = nearestTieTimes V ∩ Ioo a (a+r) := by
    rw [nearestTieTimes_realInterval_eq_image_shift X a (a+r),
      nearestTieTimes_realInterval_eq_image_shift V a (a+r),add_sub_cancel_left]
    change (fun t : ℝ ↦ a+t) '' (nearestTieTimes U ∩ Ioo 0 r) =
      (fun t : ℝ ↦ a+t) '' (nearestTieTimes (fun i ↦ V i-(a : ℂ)) ∩ Ioo 0 r)
    have hUF : U ∘ f = (fun j ↦ V j-(a : ℂ)) := by
      funext j
      change X (f j)-(a : ℂ)=_
      exact congrArg (fun z : ℂ ↦ z-(a : ℂ)) (congrFun hFV j)
    rw [nearestTieTimes_inter_Ioo_eq_of_far_outside U f j₀ r hFar,hUF]
  have hInjV : Injective (fun i ↦ dist (V i) (0 : ℂ)) := by
    intro i j h
    apply f.injective
    apply h0
    have hi : X (f i) = V i := congrFun hFV i
    have hj : X (f j) = V j := congrFun hFV j
    change dist (X (f i)) 0 = dist (X (f j)) 0
    rwa [hi,hj]
  change (poissonLineSwitchObservation p).measure.restrict (Ioo a (a+r)) =
    (lineSwitchCountingMeasure V).restrict (Ioo a (a+r))
  rw [hO,lineSwitchCountingMeasure,image_lineProperTiePairs_eq V hInjV,
    Measure.restrict_restrict measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,
    inter_comm (Ioo a (a+r)),hTie,inter_comm (nearestTieTimes V)]

theorem exists_radialSpectralPoint_mem_ball_of_count_pos (p : State) (a : ℂ) (ρ : ℝ)
    (hA : atoms p = Measure.sum (fun j ↦ Measure.dirac (radialSpectralPoint p j)))
    (hHit : 0 < borelWindowCount (ball a ρ) p) :
    ∃ j, dist (radialSpectralPoint p j) a < ρ := by
  by_contra! h
  have hz : atoms p (ball a ρ) = 0 := by
    rw [hA,Measure.sum_apply _ measurableSet_ball]
    have hTerm (j : ℕ) : Measure.dirac (radialSpectralPoint p j) (ball a ρ) = 0 := by
      rw [Measure.dirac_apply' _ measurableSet_ball,
        indicator_of_notMem (fun hB ↦ (h j).not_gt (mem_ball.mp hB))]
    simp only [hTerm,tsum_zero]
  rw [atoms_apply_eq_borelWindowCount measurableSet_ball isBounded_ball] at hz
  exact hHit.ne' (by exact_mod_cast hz)

theorem real_borelWindowCount_ball_zero (a : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    law.real {p | borelWindowCount (ball a ρ) p = 0} = Real.exp (-(Real.pi*ρ^2)) := by
  change (law (borelWindowCount (ball a ρ) ⁻¹' {0})).toReal = _
  rw [← Measure.map_apply (measurable_borelWindowCount measurableSet_ball) (measurableSet_singleton 0),
    map_law_borelWindowCount measurableSet_ball isBounded_ball,← measureReal_def,
    poissonMeasure_real_singleton]
  have hRate : ((volume (ball a ρ)).toNNReal : ℝ) = Real.pi*ρ^2 := volumeReal_complex_ball a hρ
  rw [hRate]
  simp

end PlanarPoissonSample

end NHBandPoisson
