module

public import NHBandPoisson.PoissonGuardedSwitchScores
public import NHBandPoisson.FiniteGuardedSwitchReadout
public import NHBandPoisson.PoissonSwitchCountVarianceBound

/-! On the guard event a finite disk determines the switch count on
the whole observation interval. The guard event itself only uses
the exterior of the active disk. -/

@[expose] public noncomputable section

open Function MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson.PlanarPoissonSample

open FinitePlanarPoisson (appendState finiteSwitchCountReal)

def guardedSwitchTruncation (r : ℝ) : Set ℂ := ball 0 (r+8+2*r)

def guardedSwitchExterior (r c : ℝ) : Set ℂ :=
  guardedSwitchTruncation r \ guardedSwitchActive c

theorem guardedSwitchOuter_subset_truncation {r c : ℝ} (hc : 0 ≤ c) (hcr : c ≤ r) :
    guardedSwitchOuter c ⊆ guardedSwitchTruncation r := by
  apply ball_subset_ball'
  have h : dist (c:ℂ) 0 = c := by
    rw [← Complex.ofReal_zero,Complex.isometry_ofReal.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg hc]
  rw [h]
  linarith

theorem guardedSwitchActive_subset_truncation {r c : ℝ} (hc : 0 ≤ c) (hcr : c ≤ r) :
    guardedSwitchActive c ⊆ guardedSwitchTruncation r :=
  (guardedSwitchWindows_subset_outer c 3).trans (guardedSwitchOuter_subset_truncation hc hcr)

theorem guardedSwitchLeft_subset_exterior {r c : ℝ} (hc : 0 ≤ c) (hcr : c ≤ r) :
    guardedSwitchLeft c ⊆ guardedSwitchExterior r c :=
  fun _ hz ↦ ⟨guardedSwitchOuter_subset_truncation hc hcr (guardedSwitchLeft_subset_outer c hz),
    (Set.disjoint_left.mp (disjoint_guardedSwitchLeft_active c)) hz⟩

theorem guardedSwitchRight_subset_exterior {r c : ℝ} (hc : 0 ≤ c) (hcr : c ≤ r) :
    guardedSwitchRight c ⊆ guardedSwitchExterior r c :=
  fun _ hz ↦ ⟨guardedSwitchOuter_subset_truncation hc hcr (guardedSwitchRight_subset_outer c hz),
    (Set.disjoint_left.mp (disjoint_guardedSwitchRight_active c)) hz⟩

theorem guardedSwitchEmpty_subset_exterior {r c : ℝ} (hc : 0 ≤ c) (hcr : c ≤ r) :
    guardedSwitchEmpty c ⊆ guardedSwitchExterior r c :=
  fun _ hz ↦ ⟨guardedSwitchOuter_subset_truncation hc hcr hz.1, fun he ↦ hz.2 (Or.inr he)⟩

def guardedSwitchFiniteGuardEvent (c : ℝ) : Set FinitePlanarPoisson.State :=
  {q | let M := (FinitePlanarPoisson.configuration q).measure
       M (guardedSwitchLeft c) = 1 ∧ M (guardedSwitchRight c) = 1 ∧ M (guardedSwitchEmpty c) = 0}

theorem measurableSet_guardedSwitchFiniteGuardEvent (c : ℝ) :
    MeasurableSet (guardedSwitchFiniteGuardEvent c) := by
  have hCfg := PlanarVagueMeasure.measurable_measure.comp FinitePlanarPoisson.continuous_configuration.measurable
  exact (measurableSet_eq_fun ((Measure.measurable_coe (measurableSet_guardedSwitchWindows c 0)).comp hCfg)
    measurable_const).inter
      ((measurableSet_eq_fun ((Measure.measurable_coe (measurableSet_guardedSwitchWindows c 1)).comp hCfg)
        measurable_const).inter
        (measurableSet_eq_fun ((Measure.measurable_coe (measurableSet_guardedSwitchWindows c 2)).comp hCfg)
          measurable_const))

theorem mem_guardedSwitchGuardEvent_iff_of_restriction {r c : ℝ} (hc : 0 ≤ c) (hcr : c ≤ r)
    {p : State} {q : FinitePlanarPoisson.State}
    (hR : (FinitePlanarPoisson.configuration q).measure = (atoms p).restrict (guardedSwitchExterior r c)) :
    p ∈ guardedSwitchGuardEvent c ↔ q ∈ guardedSwitchFiniteGuardEvent c := by
  let M := (FinitePlanarPoisson.configuration q).measure
  have hCount {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B)
      (hSub : B ⊆ guardedSwitchExterior r c) : M B = (borelWindowCount B p:ℝ≥0∞) := by
    change (FinitePlanarPoisson.configuration q).measure B = _
    rw [hR,Measure.restrict_apply hB,inter_eq_left.mpr hSub,atoms_apply_eq_borelWindowCount hB hBb]
  change (borelWindowCount (guardedSwitchLeft c) p = 1 ∧
    borelWindowCount (guardedSwitchRight c) p = 1 ∧ borelWindowCount (guardedSwitchEmpty c) p = 0) ↔
    (M (guardedSwitchLeft c) = 1 ∧ M (guardedSwitchRight c) = 1 ∧ M (guardedSwitchEmpty c) = 0)
  rw [hCount (B:=guardedSwitchLeft c) (measurableSet_guardedSwitchWindows c 0) (isBounded_guardedSwitchWindows c 0)
      (guardedSwitchLeft_subset_exterior hc hcr),
    hCount (B:=guardedSwitchRight c) (measurableSet_guardedSwitchWindows c 1) (isBounded_guardedSwitchWindows c 1)
      (guardedSwitchRight_subset_exterior hc hcr),
    hCount (B:=guardedSwitchEmpty c) (measurableSet_guardedSwitchWindows c 2) (isBounded_guardedSwitchWindows c 2)
      (guardedSwitchEmpty_subset_exterior hc hcr)]
  simp

theorem exists_guardedSwitchFiniteGuards {c : ℝ} {q : FinitePlanarPoisson.State}
    (hG : q ∈ guardedSwitchFiniteGuardEvent c)
    (hAvoid : ∀ k : Fin q.1, q.2 k.val ∉ guardedSwitchActive c) :
    ∃ l j : Fin q.1, q.2 l.val ∈ guardedSwitchLeft c ∧ q.2 j.val ∈ guardedSwitchRight c ∧
      ∀ k : Fin q.1, k ≠ l → k ≠ j → q.2 k.val ∉ guardedSwitchOuter c := by
  obtain ⟨l,hl,hL⟩ := FinitePlanarPoisson.exists_unique_activeLabel_of_measure_configuration_eq_one q
    (measurableSet_guardedSwitchWindows c 0) hG.1
  obtain ⟨j,hj,hJ⟩ := FinitePlanarPoisson.exists_unique_activeLabel_of_measure_configuration_eq_one q
    (measurableSet_guardedSwitchWindows c 1) hG.2.1
  refine ⟨l,j,hl,hj,fun k hkl hkj hk ↦ ?_⟩
  have hNot := FinitePlanarPoisson.activeLabel_notMem_of_measure_configuration_eq_zero q
    (measurableSet_guardedSwitchWindows c 2) hG.2.2 k
  apply hNot
  refine ⟨hk,?_⟩
  rintro ((h | h) | h)
  · exact hkl (hL k h)
  · exact hkj (hJ k h)
  · exact hAvoid k h

theorem injective_originDistance_of_restrictedConfiguration (p : State) (q : FinitePlanarPoisson.State)
    (D : Set ℂ)
    (hRad : Injective (fun j ↦ dist (radialSpectralPoint p j) (0:ℂ)))
    (hA : atoms p = Measure.sum (fun j ↦ Measure.dirac (radialSpectralPoint p j)))
    (hR : (FinitePlanarPoisson.configuration q).measure = (atoms p).restrict D) :
    Injective (fun i : Fin q.1 ↦ dist (q.2 i.val) (0:ℂ)) := by
  have hI : Injective (radialSpectralPoint p) := fun _ _ h ↦ hRad (congrArg (fun z : ℂ ↦ dist z 0) h)
  have h := finiteActiveLabels_of_restrictedConfiguration p q D hI hA hR
  intro i j hij
  obtain ⟨⟨a,ha⟩,_⟩ := h.2 ▸ (mem_range_self i : q.2 i.val ∈ range (fun k : Fin q.1 ↦ q.2 k.val))
  obtain ⟨⟨b,hb⟩,_⟩ := h.2 ▸ (mem_range_self j : q.2 j.val ∈ range (fun k : Fin q.1 ↦ q.2 k.val))
  have hab : a = b := hRad (by
    change dist (radialSpectralPoint p a) 0 = dist (radialSpectralPoint p b) 0
    rwa [ha,hb])
  apply h.1
  exact ha.symm.trans (hab ▸ hb)

theorem count_active_finiteState_eq_borelWindowCount {c : ℝ} {p : State}
    {v : FinitePlanarPoisson.State}
    (hR : (FinitePlanarPoisson.configuration v).measure = (atoms p).restrict (guardedSwitchActive c)) :
    v.1 = borelWindowCount (guardedSwitchActive c) p := by
  have h := congrArg (fun M : Measure ℂ ↦ M univ) hR
  change (FinitePlanarPoisson.configuration v).measure univ = _ at h
  rw [FinitePlanarPoisson.measure_configuration_univ_eq_count,Measure.restrict_apply_univ,
    atoms_apply_eq_borelWindowCount (B:=guardedSwitchActive c) measurableSet_ball isBounded_ball] at h
  exact_mod_cast h

theorem appendState_configuration_eq_restrict_guardedSwitchTruncation
    {r c : ℝ} (hc : 0 ≤ c) (hcr : c ≤ r) {p : State} {q v : FinitePlanarPoisson.State}
    (hQ : (FinitePlanarPoisson.configuration q).measure = (atoms p).restrict (guardedSwitchExterior r c))
    (hV : (FinitePlanarPoisson.configuration v).measure = (atoms p).restrict (guardedSwitchActive c)) :
    (FinitePlanarPoisson.configuration (appendState v q)).measure =
      (atoms p).restrict (guardedSwitchTruncation r) := by
  have h := Measure.restrict_inter_add_sdiff (μ:=atoms p) (t:=guardedSwitchActive c)
    (guardedSwitchTruncation r) measurableSet_ball
  rw [inter_eq_right.mpr (guardedSwitchActive_subset_truncation hc hcr)] at h
  rw [FinitePlanarPoisson.measure_configuration_appendState,hQ,hV]
  exact h

theorem poissonLineSwitchCountReal_eq_finiteSwitchCountReal_of_guards {r c : ℝ}
    (hc : 0 ≤ c) (hcr : c < r) {p : State} {q : FinitePlanarPoisson.State}
    (hRad : Injective (fun j ↦ dist (radialSpectralPoint p j) (0:ℂ)))
    (hA : atoms p = Measure.sum (fun j ↦ Measure.dirac (radialSpectralPoint p j)))
    (hO : (poissonLineSwitchObservation p).measure =
      Measure.count.restrict (nearestTieTimes (radialSpectralPoint p)))
    (hR : (FinitePlanarPoisson.configuration q).measure = (atoms p).restrict (guardedSwitchTruncation r))
    (hG : p ∈ guardedSwitchGuardEvent c) :
    poissonLineSwitchCountReal r p = finiteSwitchCountReal r q := by
  let D := ball (0:ℂ) (r+8)
  have hSub : guardedSwitchLeft c ⊆ D := by
    apply (guardedSwitchLeft_subset_outer c).trans
    apply ball_subset_ball'
    rw [← Complex.ofReal_zero,Complex.isometry_ofReal.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg hc]
    linarith
  have hN : borelWindowCount (guardedSwitchLeft c) p = 1 := hG.1
  have hHit : 0 < borelWindowCount D p := by
    have hLe := measure_mono (μ:=atoms p) hSub
    rw [atoms_apply_eq_borelWindowCount (B:=guardedSwitchLeft c) (measurableSet_guardedSwitchWindows c 0)
      (isBounded_guardedSwitchWindows c 0),atoms_apply_eq_borelWindowCount (B:=D) measurableSet_ball isBounded_ball,hN] at hLe
    exact Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hLe)
  have h := localLineSwitchMeasure_eq_of_restricted_disk p q 0 r (r+8) (hc.trans hcr.le)
    hRad hA hO hR (exists_radialSpectralPoint_mem_ball_of_count_pos p 0 (r+8) hA hHit)
  have he := congrArg (fun M : Measure ℝ ↦ (M univ).toReal) h
  simpa only [poissonLocalLineSwitchMeasure,finiteSwitchCountReal,Measure.restrict_apply_univ,
    zero_add,poissonLineSwitchCountReal,poissonLineSwitchCount] using he

end NHBandPoisson.PlanarPoissonSample
