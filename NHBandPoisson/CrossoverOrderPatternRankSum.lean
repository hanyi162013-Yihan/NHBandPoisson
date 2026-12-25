module

public import NHBandPoisson.CrossoverOrderPatternFibers
public import Mathlib.Data.Fintype.Powerset

/-! The dependence on matrix rank separates from the ordered
patterns via the binomial count of distinct vertices. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

variable {J : Type*} [Fintype J] [DecidableEq J]

open Classical in
def crossoverOrderPatternCoefficient (F : ∀ n : ℕ,(J→Fin n)→ℝ) (j : ℕ) : ℝ :=
  ∑ g : {g : J→Fin j // Function.Surjective g},F j g.val

set_option maxHeartbeats 6800000 in
theorem sum_crossoverOrderPattern_binomial (F : ∀ n : ℕ,(J→Fin n)→ℝ)
    (hF : ∀ {m n : ℕ} (e : Fin m ↪o Fin n) (f : J→Fin m),F n (e ∘ f)=F m f) (k : ℕ) :
    (∑ f : J→Fin k,F k f)=
      ∑ j∈Finset.range (k+1),(k.choose j:ℝ)*crossoverOrderPatternCoefficient F j := by
  classical
  let S (f : J→Fin k) := Finset.univ.image f
  let G (j : ℕ) := crossoverOrderPatternCoefficient F j
  have hFib :
      (∑ f : J→Fin k,F k f)=
        ∑ u : Finset (Fin k),∑ f ∈ Finset.univ.filter (fun f ↦ S f=u),F k f :=
    (Finset.sum_fiberwise_of_maps_to (g:=S) (s:=Finset.univ) (t:=Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _) (F k)).symm
  have hReduce (u : Finset (Fin k)) : (∑ f ∈ Finset.univ.filter (fun f ↦ S f=u),F k f)=G u.card :=
    sum_crossoverOrderPatternFiber F hF u rfl
  have hCard (u : Finset (Fin k)) : u.card∈Finset.range (k+1) :=
    Finset.mem_range.mpr ((u.card_le_univ.trans_eq (Fintype.card_fin k)).trans_lt (Nat.lt_succ_self k))
  have hP (j : ℕ) : (Finset.univ.filter (fun u : Finset (Fin k) ↦ u.card=j))=
      (Finset.univ : Finset (Fin k)).powersetCard j := by
    ext u
    simp
  rw [hFib]
  simp_rw [hReduce]
  rw [← Finset.sum_fiberwise_of_maps_to' (g:=Finset.card) (s:=Finset.univ)
    (t:=Finset.range (k+1)) (fun u _ ↦ hCard u) G]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hP,Finset.sum_const,nsmul_eq_mul,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

set_option maxHeartbeats 6200000 in
theorem sum_crossoverOrderPattern_binomial_of_support (F : ∀ n : ℕ,(J→Fin n)→ℝ)
    (hF : ∀ {m n : ℕ} (e : Fin m ↪o Fin n) (f : J→Fin m),F n (e ∘ f)=F m f)
    (d : ℕ) (hSupport : ∀ k (f : J→Fin k),d<(Finset.univ.image f).card → F k f=0) (k : ℕ) :
    (∑ f : J→Fin k,F k f)=
      ∑ j∈Finset.range (d+1),(k.choose j:ℝ)*crossoverOrderPatternCoefficient F j := by
  classical
  have hC (j : ℕ) (hj : d<j) : crossoverOrderPatternCoefficient F j=0 := by
    unfold crossoverOrderPatternCoefficient
    apply Finset.sum_eq_zero
    intro g _
    apply hSupport
    have hImage : Finset.univ.image g.val=Finset.univ := by
      ext x
      constructor
      · intro _
        exact Finset.mem_univ x
      · intro _
        obtain ⟨i,hi⟩ := g.property x
        exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
    simpa only [hImage,Finset.card_univ,Fintype.card_fin] using hj
  rw [sum_crossoverOrderPattern_binomial F hF]
  rcases le_total k d with hk | hd
  · apply Finset.sum_subset (f:=fun j : ℕ ↦ (k.choose j:ℝ)*crossoverOrderPatternCoefficient F j)
      (Finset.range_mono (Nat.succ_le_succ hk))
    intro j _ hj
    have hlt : k<j := by
      have hn : ¬j<k+1 := fun h ↦ hj (Finset.mem_range.mpr h)
      omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  · symm
    apply Finset.sum_subset (f:=fun j : ℕ ↦ (k.choose j:ℝ)*crossoverOrderPatternCoefficient F j)
      (Finset.range_mono (Nat.succ_le_succ hd))
    intro j _ hj
    have hlt : d<j := by
      have hn : ¬j<d+1 := fun h ↦ hj (Finset.mem_range.mpr h)
      omega
    simp [hC j hlt]

end NHBandPoisson
