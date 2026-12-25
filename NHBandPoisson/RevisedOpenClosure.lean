module

public import NHBandPoisson.RevisedOpenBoundary

/-! The cost estimate with capped exterior energies and no
admissibility restriction. The same insertion inequality controls the
number of boundary edges as a set grows out from a singleton. -/

@[expose] public noncomputable section

open Finset

namespace NHBandPoisson.RevisedOpen

variable {I : Type*} [Fintype I] [DecidableEq I] {W : ℕ}
    {P : I → I → Prop} [DecidableRel P] {D S : Finset I}
    {C ε : ℝ} {e : I → ℝ} {u v : I}

theorem Controlled.all_sets (h : Controlled P W D C ε e) (hc : Chain P D)
    (he : ∀ i,0≤e i) (hε : ε≤1) (hC : 0≤C)
    (hw : costFactor C*Real.log (2*(W:ℝ)) ≤ ε*W) {S : Finset I} (hs : S.Nonempty) :
    (∑ i∈S,e i) ≤ costFactor C*((S.card:ℝ)*Real.log (2*(W:ℝ))+
      boundaryCost P W D S (capped W ε e)) := by
  by_cases ha : Admissible P W ε S e
  · have h₁ := le_of_not_gt (fun h' ↦ h S hs ⟨ha,h'⟩)
    have hb : boundaryCost P W D S (capped W ε e)=boundaryCost P W D S e := by
      unfold boundaryCost
      exact congrArg (·+_) (sum_congr rfl fun p hp ↦ ite_eq_left (ha p hp))
    rw [hb]
    exact h₁
  unfold Admissible at ha
  push Not at ha
  obtain ⟨⟨u,v⟩,hu,hv⟩ := ha
  have hv' : v∉S := (mem_edgeBoundary.mp hu).2.1
  have he' : capped W ε e v=W := ite_eq_right (not_le.mpr hv)
  have hsum := Controlled.all_sets h hc he hε hC hw (insert_nonempty v S)
  have hb := boundary_insert hc (fun i ↦ (capped_unit he hε i).1)
    (fun i ↦ (capped_unit he hε i).2) hu he'
  rw [sum_insert hv',card_insert_of_notMem hv',Nat.cast_succ] at hsum
  have hK : 0≤costFactor C := by unfold costFactor; positivity
  change ε*W<e v at hv
  linarith only [hsum,hw,hv,mul_le_mul_of_nonneg_left hb hK]
termination_by Sᶜ.card
decreasing_by
  rw [card_compl,card_compl,card_insert_of_notMem hv']
  have hlt := (card_insert_of_notMem hv').symm.trans_le (card_le_univ (insert v S))
  omega

def Thin (P : I → I → Prop) [DecidableRel P] (D S : Finset I) :=
  (edgeBoundary P S).card+(S∩D).card≤2

theorem Chain.single (h : Chain P D) (i : I) : Thin P D {i} := by
  have he : edgeBoundary P {i} = {i} ×ˢ neighbors P i := by
    ext ⟨u,v⟩
    simp [mem_edgeBoundary,neighbors]
    grind
  rw [Thin,he,card_product,card_singleton,one_mul,singleton_inter]
  by_cases hi : i∈D <;> simpa [hi] using h.degree i

theorem Thin.add_vertex (h : Thin P D S) (hc : Chain P D) (hu : (u,v)∈edgeBoundary P S) :
    Thin P D (insert v S) := by
  have he := boundary_insert (W:=1) (e:=fun _ ↦ 1) hc (by simp) (by simp) hu (by simp)
  simp only [boundaryCost,sum_const,nsmul_eq_mul,mul_one,Nat.cast_one] at he
  have h₁ : (edgeBoundary P (insert v S)).card+(insert v S ∩ D).card ≤
      (edgeBoundary P S).card+(S ∩ D).card := by exact_mod_cast he
  exact h₁.trans h

def grow (P : I → I → Prop) [DecidableRel P] (S : Finset I) :=
  S ∪ (edgeBoundary P S).image Prod.snd

theorem grow_subset : S⊆grow P S := subset_union_left

theorem Thin.card_grow (h : Thin P D S) : (grow P S).card ≤ S.card+2 :=
  (card_union_le ..).trans (Nat.add_le_add_left (card_image_le.trans
    ((Nat.le_add_right _ _).trans h)) _)

theorem Thin.expand (h : Thin P D S) (hc : Chain P D) :
    Thin P D (grow P S) := by
  have ht (T : Finset I) (ht : T⊆(edgeBoundary P S).image Prod.snd) : Thin P D (S ∪ T) := by
    induction T using Finset.induction_on with
    | empty => simpa using h
    | insert v T hv ih =>
      obtain ⟨⟨u,w⟩,hu,hw⟩ := mem_image.mp (ht (mem_insert_self _ _))
      change w=v at hw
      subst w
      obtain ⟨hu,hv',hp⟩ := mem_edgeBoundary.mp hu
      rw [union_insert]
      exact (ih ((subset_insert _ _).trans ht)).add_vertex hc
        (mem_edgeBoundary.mpr ⟨mem_union_left _ hu,fun h ↦ (mem_union.mp h).elim hv' hv,hp⟩)
  exact ht _ (Subset.refl _)

end NHBandPoisson.RevisedOpen
