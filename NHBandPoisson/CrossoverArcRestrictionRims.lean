module

public import NHBandPoisson.CrossoverArcEndpointTrace

/-! The difference between the full-ring and arc root sums is controlled
by restriction of the core marks and the two traces of the rim marks. -/

@[expose] public noncomputable section

open Matrix Polynomial Finset
open scoped BigOperators

namespace NHBandPoisson

variable {W L : ℕ}
local notation "I" => Site W L
local notation "M" => BandMatrix W L

theorem crossoverArcEndpointTrace_add_mark
    (U : Finset I) (A : M) (H η η' : I→ℂ) (ε : ℂ) (f : ℂ→ℂ) :
    crossoverArcEndpointTrace U A H (η+η') ε f =
      crossoverArcEndpointTrace U A H η ε f+crossoverArcEndpointTrace U A H η' ε f := by
  change crossoverArcEndpointTrace U A H (fun i ↦ η i+η' i) ε f=_
  simpa only [Fintype.sum_bool,Bool.false_eq_true,ite_true,ite_false,Pi.add_apply] using
    (crossoverArcEndpointTrace_sum_marks U A H (fun b : Bool ↦ if b then η else η') ε f)

theorem crossoverArcSiteIndicator_core_add_rim (U V : Finset I) (hVU : V⊆U) :
    crossoverArcSiteIndicator U=crossoverArcSiteIndicator V+crossoverArcSiteIndicator (U\V) := by
  funext i
  by_cases hV : i∈V
  · simp [crossoverArcSiteIndicator,hV,hVU hV]
  · simp [crossoverArcSiteIndicator,hV]

theorem sum_crossoverArcSiteIndicator_partition {J : Type*} [Fintype J]
    (U : Finset I) (V : J→Finset I) (hVU : ∀ j,V j⊆U)
    (hDis : Pairwise (fun a b ↦ Disjoint (V a) (V b)))
    (hCov : ∀ i∈U,∃ j,i∈V j) (i : I) :
    (∑ j,crossoverArcSiteIndicator (V j) i)=crossoverArcSiteIndicator U i := by
  classical
  by_cases hi : i∈U
  · obtain ⟨j,hj⟩ := hCov i hi
    rw [Finset.sum_eq_single j]
    · simp [crossoverArcSiteIndicator,hi,hj]
    · intro j' _ hj'
      have hn : i∉V j' := fun h ↦ Finset.disjoint_left.mp (hDis hj') h hj
      simp [crossoverArcSiteIndicator,hn]
    · simp
  · have hn (j : J) : i∉V j := fun h ↦ hi (hVU j h)
    simp [crossoverArcSiteIndicator,hi,hn]

theorem norm_crossoverArcEndpointTrace_partition_difference_le
    {J : Type*} [Fintype J] (U : Finset I) (V C : J→Finset I)
    (hVU : ∀ j,V j⊆U) (hCV : ∀ j,C j⊆V j)
    (hDis : Pairwise (fun a b ↦ Disjoint (V a) (V b)))
    (hCov : ∀ i∈U,∃ j,i∈V j)
    (A : M) (H : I→ℂ) (ε : ℂ) (f : ℂ→ℂ) :
    let t (S R : Finset I) := crossoverArcEndpointTrace S A H (crossoverArcSiteIndicator R) ε f
    let E j := V j\C j
    ‖t U U-(∑ j,t (V j) (V j))‖≤
      ∑ j,(‖t U (C j)-t (V j) (C j)‖+‖t U (E j)‖+‖t (V j) (E j)‖) := by
  intro t E
  have hSum : t U U=∑ j,t U (V j) := by
    change crossoverArcEndpointTrace U A H (crossoverArcSiteIndicator U) ε f=_
    rw [← show (fun i ↦ ∑ j,crossoverArcSiteIndicator (V j) i)=crossoverArcSiteIndicator U
      from funext (sum_crossoverArcSiteIndicator_partition U V hVU hDis hCov)]
    exact crossoverArcEndpointTrace_sum_marks _ _ _ _ _ _
  have hSplit (S : Finset I) (j : J) : t S (V j)=t S (C j)+t S (E j) := by
    change crossoverArcEndpointTrace S A H (crossoverArcSiteIndicator (V j)) ε f=_
    rw [crossoverArcSiteIndicator_core_add_rim (V j) (C j) (hCV j)]
    exact crossoverArcEndpointTrace_add_mark _ _ _ _ _ _ _
  rw [hSum,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [hSplit U,hSplit (V j)]
  have hEq : t U (C j)+t U (E j)-(t (V j) (C j)+t (V j) (E j))=
      (t U (C j)-t (V j) (C j))+t U (E j)+(-t (V j) (E j)) := by abel
  rw [hEq]
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (by rw [norm_neg]))

end NHBandPoisson
