module

public import NHBandPoisson.MatchingConfigurationCongruence
public import NHBandPoisson.PlanarVagueSecondCountable

/-! On bounded configurations with uniformly bounded counts, small
matching displacement controls every bounded continuous test of a tuple. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped Topology BigOperators

namespace NHBandPoisson.FinitePlanarPoisson

def activeLabelEquiv (n : ℕ) : Fin n ≃ ↥(Finset.range n) where
  toFun j := ⟨j.val,Finset.mem_range.mpr j.isLt⟩
  invFun j := ⟨j.val,Finset.mem_range.mp j.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem configuration_eq_ofFinite_reindexed (p : State) {n : ℕ} (e : Fin n ≃ ↥(Finset.range p.1)) :
    configuration p = PlanarVagueMeasure.ofFinite (fun j ↦ p.2 (e j).val) := by
  apply PlanarVagueMeasure.ext_measure
  rw [measure_configuration]
  change (∑ j ∈ Finset.range p.1,Measure.dirac (p.2 j)) =
    ∑ j,Measure.dirac (p.2 (e j).val)
  rw [← Finset.sum_coe_sort]
  exact (Equiv.sum_comp e (fun j ↦ Measure.dirac (p.2 j.val))).symm

variable {I : Type*} [Fintype I]

def configurationFamilyFromLabels {M : ℕ} (n : I → Fin (M+1)) (x : I → Fin M → ℂ) (i : I) :
    PlanarVagueMeasure :=
  PlanarVagueMeasure.ofFinite (fun j : Fin (n i).val ↦
    x i ⟨j.val,j.isLt.trans_le (Nat.le_of_lt_succ (n i).isLt)⟩)

omit [Fintype I] in
theorem continuous_configurationFamilyFromLabels {M : ℕ} (n : I → Fin (M+1)) :
    Continuous (configurationFamilyFromLabels n) :=
  continuous_pi fun i ↦ PlanarVagueMeasure.continuous_ofFinite.comp
    (continuous_pi fun _ ↦ (continuous_apply _).comp (continuous_apply i))

theorem exists_matching_displacement_for_continuousFamilyTest
    (F : C((I → PlanarVagueMeasure),ℝ)) (M : ℕ) {K ε : ℝ} (hK : 0≤K) (hε : 0<ε) :
    ∃ r>0, ∀ (p q : I → State),
      (∀ i,(p i).1 ≤ M) →
      (∀ i j,j∈Finset.range (p i).1 → (p i).2 j∈closedBall (0:ℂ) K) →
      (∀ i j,j∈Finset.range (q i).1 → (q i).2 j∈closedBall (0:ℂ) K) →
      (∀ i,MatchesWithin r (p i) (q i)) →
      |F (fun i ↦ configuration (p i))-F (fun i ↦ configuration (q i))|<ε := by
  classical
  let S : Set (I → Fin M → ℂ) := univ.pi fun _ ↦ univ.pi fun _ ↦ closedBall (0:ℂ) K
  have hS : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
  have hD (n : I → Fin (M+1)) :
      ∃ d>0,∀ x∈S,∀ y∈S,dist x y≤d →
        dist (F (configurationFamilyFromLabels n x)) (F (configurationFamilyFromLabels n y))<ε := by
    obtain ⟨d,hd,h⟩ := Metric.uniformContinuousOn_iff_le.mp
      (hS.uniformContinuousOn_of_continuous
        (F.continuous.comp (continuous_configurationFamilyFromLabels n)).continuousOn) (ε/2) (by positivity)
    exact ⟨d,hd,fun x hx y hy hxy ↦ (h x hx y hy hxy).trans_lt (by linarith)⟩
  choose d hd hBound using hD
  let T : Finset (I → Fin (M+1)) := Finset.univ
  have hT : T.Nonempty := ⟨fun _ ↦ 0,Finset.mem_univ _⟩
  let r := T.inf' hT d
  have hr : 0<r := (Finset.lt_inf'_iff hT).mpr fun n _ ↦ hd n
  have hrD (n : I → Fin (M+1)) : r≤d n := Finset.inf'_le d (Finset.mem_univ n)
  refine ⟨r,hr,?_⟩
  intro p q hM hp hq hMatch
  choose e he using hMatch
  let n (i : I) : Fin (M+1) := ⟨(p i).1,Nat.lt_succ_of_le (hM i)⟩
  let X (i : I) (j : Fin M) : ℂ := if j.val<(p i).1 then (p i).2 j.val else 0
  let Y (i : I) (j : Fin M) : ℂ :=
    if hj : j.val<(p i).1 then (q i).2 (e i ⟨j.val,Finset.mem_range.mpr hj⟩).val else 0
  have hZero : (0:ℂ)∈closedBall (0:ℂ) K := mem_closedBall_self hK
  have hX : X∈S := by
    intro i _ j _
    by_cases hj : j.val<(p i).1
    · simpa [X,hj] using hp i j.val (Finset.mem_range.mpr hj)
    · simpa [X,hj] using hZero
  have hY : Y∈S := by
    intro i _ j _
    by_cases hj : j.val<(p i).1
    · let l := e i ⟨j.val,Finset.mem_range.mpr hj⟩
      change (if h : j.val<(p i).1 then (q i).2 (e i ⟨j.val,Finset.mem_range.mpr h⟩).val else 0)∈_
      rw [dite_eq_left hj]
      exact hq i l.val l.property
    · simpa [Y,hj] using hZero
  have hDist : dist X Y≤r := by
    apply (dist_pi_le_iff hr.le).mpr
    intro i
    apply (dist_pi_le_iff hr.le).mpr
    intro j
    by_cases hj : j.val<(p i).1
    · simp only [X,Y,ite_eq_left hj,dite_eq_left hj,dist_eq_norm]
      exact he i ⟨j.val,Finset.mem_range.mpr hj⟩
    · simp only [X,Y,ite_eq_right hj,dite_eq_right hj,dist_self]
      exact hr.le
  have hXE : configurationFamilyFromLabels n X = fun i ↦ configuration (p i) := by
    funext i
    rw [configuration_eq_ofFinite_reindexed (p i) (activeLabelEquiv (p i).1)]
    unfold configurationFamilyFromLabels
    apply congrArg PlanarVagueMeasure.ofFinite
    funext j
    change (if j.val<(p i).1 then (p i).2 j.val else 0)=(p i).2 j.val
    rw [ite_eq_left j.isLt]
  have hYE : configurationFamilyFromLabels n Y = fun i ↦ configuration (q i) := by
    funext i
    rw [configuration_eq_ofFinite_reindexed (q i) ((activeLabelEquiv (p i).1).trans (e i))]
    unfold configurationFamilyFromLabels
    apply congrArg PlanarVagueMeasure.ofFinite
    funext j
    change (if hj : j.val<(p i).1 then (q i).2 (e i ⟨j.val,Finset.mem_range.mpr hj⟩).val else 0)=_
    rw [dite_eq_left j.isLt]
    rfl
  have h := hBound n X hX Y hY (hDist.trans (hrD n))
  rwa [hXE,hYE,Real.dist_eq] at h

end NHBandPoisson.FinitePlanarPoisson
