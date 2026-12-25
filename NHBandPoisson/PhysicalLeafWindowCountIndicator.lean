module

public import NHBandPoisson.PhysicalLeafWindowLawLimit
public import NHBandPoisson.WeakConditioningContinuousIndicator

/-! On bounded window configurations, conditioning on the number of
periodic eigenvalues is implemented by a bounded continuous test. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology CompactlySupported

namespace NHBandPoisson

open FinitePlanarPoisson

def physicalLeafPeriodicTotalEvent {I : Type*} (B : Set ℂ) (m : ℕ) :
    Set (PhysicalLeafView I→PlanarVagueMeasure) :=
  {q | planarVagueWindowCount B (q (.inl (some none)))=m}

theorem measurableSet_physicalLeafPeriodicTotalEvent {I : Type*} {B : Set ℂ}
    (hB : MeasurableSet B) (m : ℕ) :
    MeasurableSet (physicalLeafPeriodicTotalEvent (I:=I) B m) := by
  let c : PhysicalLeafView I := .inl (some none)
  exact ((measurable_planarVagueWindowCount hB).comp
    (measurable_pi_apply c)) (measurableSet_singleton m)

theorem windowCount_configuration_eq_state_count {B : Set ℂ} (hB : MeasurableSet B) (q : State)
    (hQ : ∀ j∈Finset.range q.1,q.2 j∈B) :
    planarVagueWindowCount B (configuration q)=q.1 := by
  have hMeasure : (configuration q).measure B=q.1 := by
    rw [measure_configuration,Measure.finsetSum_apply]
    calc
      _=∑ j∈Finset.range q.1,(1:ℝ≥0∞) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Measure.dirac_apply' _ hB,Set.indicator_of_mem (hQ j hj)]
        rfl
      _=_ := by simp
  change ⌊((configuration q).measure B).toReal⌋₊=q.1
  rw [hMeasure,ENNReal.toReal_natCast,Nat.floor_natCast]

theorem testIntegral_configuration_eq_state_count {B : Set ℂ} (f : C_c(ℂ,ℝ)) (hf : ∀ w∈B,f w=1)
    (q : State) (hQ : ∀ j∈Finset.range q.1,q.2 j∈B) :
    PlanarVagueMeasure.testIntegral f (configuration q)=q.1 := by
  rw [testIntegral_configuration]
  calc
    _=∑ j∈Finset.range q.1,(1:ℝ) := Finset.sum_congr rfl fun j hj ↦ hf _ (hQ j hj)
    _=_ := by simp

theorem abs_natCast_sub_ge_one {n m : ℕ} (h : n≠m) : (1:ℝ)≤|(n:ℝ)-(m:ℝ)| := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hh : (n:ℝ)+1≤m := by exact_mod_cast Nat.succ_le_of_lt hlt
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hh : (m:ℝ)+1≤n := by exact_mod_cast Nat.succ_le_of_lt hgt
    rw [abs_of_nonneg (by linarith)]
    linarith

theorem exists_physicalLeafPeriodicCountIndicator {I : Type*} {B : Set ℂ}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) (m : ℕ) :
    ∃ w : BoundedContinuousFunction (PhysicalLeafView I→PlanarVagueMeasure) ℝ,
      ∀ (x : PhysicalLeafView I→PlanarVagueMeasure) (q : State),
        x (.inl (some none))=configuration q →
        (∀ j∈Finset.range q.1,q.2 j∈B) →
        w x=(physicalLeafPeriodicTotalEvent B m).indicator (1:(PhysicalLeafView I→PlanarVagueMeasure)→ℝ) x := by
  obtain ⟨R,_,hBR⟩ := hBb.subset_ball_lt 0 (0:ℂ)
  obtain ⟨f,hOne,hCompact,_,_⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (isCompact_closedBall (0:ℂ) R) (isOpen_ball (x:=(0:ℂ)) (ε:=R+1))
    (closedBall_subset_ball (by linarith : R<R+1))
  let g : C_c(ℂ,ℝ) := ⟨f,hCompact⟩
  let H (x : PhysicalLeafView I→PlanarVagueMeasure) := PlanarVagueMeasure.testIntegral g (x (.inl (some none)))
  have hH : Continuous H := (PlanarVagueMeasure.continuous_testIntegral g).comp (continuous_apply _)
  let F (x : PhysicalLeafView I→PlanarVagueMeasure) := max 0 (1-|H x-(m:ℝ)|)
  have hF : Continuous F := continuous_const.max (continuous_const.sub ((hH.sub continuous_const).abs))
  have hBnd (x) : F x∈Icc (0:ℝ) 1 := by
    exact ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _ (abs_nonneg _))⟩
  let w : BoundedContinuousFunction (PhysicalLeafView I→PlanarVagueMeasure) ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨F,hF⟩ 1 (fun x y ↦ by
      change dist (F x) (F y)≤1
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith only [(hBnd x).1,(hBnd x).2,(hBnd y).1,(hBnd y).2])
  refine ⟨w,?_⟩
  intro x q hConfig hQ
  have hCount : H x=q.1 := by
    unfold H
    rw [hConfig]
    exact testIntegral_configuration_eq_state_count g
      (fun _ hv ↦ hOne (ball_subset_closedBall (hBR hv))) q hQ
  have hE : x∈physicalLeafPeriodicTotalEvent B m ↔ q.1=m := by
    change planarVagueWindowCount B (x (.inl (some none)))=m ↔ q.1=m
    rw [hConfig,windowCount_configuration_eq_state_count hB q hQ]
  change max 0 (1-|H x-(m:ℝ)|)=_
  rw [hCount]
  by_cases h : q.1=m
  · rw [h,sub_self,abs_zero,sub_zero,max_eq_right zero_le_one,indicator_of_mem (hE.mpr h)]
    rfl
  · rw [max_eq_left (sub_nonpos.mpr (abs_natCast_sub_ge_one h)),indicator_of_notMem (hE.not.mpr h)]

end NHBandPoisson
