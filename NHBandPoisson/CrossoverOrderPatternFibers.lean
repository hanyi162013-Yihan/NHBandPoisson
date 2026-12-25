module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

/-! A finite index pattern with a given image is a surjection onto
the ordered ranks of that image. This allows rank-independent weights
to be summed over patterns of a fixed number of distinct indices. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

variable {J : Type*} [Fintype J] [DecidableEq J]

set_option maxHeartbeats 6500000 in
def crossoverOrderPatternFiberEquiv {k j : ℕ} (S : Finset (Fin k)) (hS : S.card=j) :
    {f : J→Fin k // Finset.univ.image f=S} ≃ {g : J→Fin j // Function.Surjective g} := by
  classical
  let e := S.orderIsoOfFin hS
  have hMem (f : {f : J→Fin k // Finset.univ.image f=S}) (i : J) : f.val i∈S := by
    have hi : f.val i∈Finset.univ.image f.val := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    exact (congrArg (fun U : Finset (Fin k) ↦ f.val i∈U) f.property).mp hi
  let read (f : {f : J→Fin k // Finset.univ.image f=S}) (i : J) :=
    e.symm ⟨f.val i,hMem f i⟩
  let write (g : J→Fin j) (i : J) := (e (g i)).val
  refine ⟨fun f ↦ ⟨read f,?_⟩,fun g ↦ ⟨write g.val,?_⟩,?_,?_⟩
  · intro x
    have hx : (e x).val∈Finset.univ.image f.val := f.property.symm ▸ (e x).property
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
    refine ⟨i,e.injective ?_⟩
    change e (e.symm ⟨f.val i,hMem f i⟩)=e x
    rw [e.apply_symm_apply]
    exact Subtype.ext hi
  · ext a
    constructor
    · intro ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact (e (g.val i)).property
    · intro ha
      obtain ⟨i,hi⟩ := g.property (e.symm ⟨a,ha⟩)
      apply Finset.mem_image.mpr
      refine ⟨i,Finset.mem_univ _,?_⟩
      change (e (g.val i)).val=a
      rw [hi,e.apply_symm_apply]
  · intro f
    apply Subtype.ext
    funext i
    change (e (e.symm ⟨f.val i,hMem f i⟩)).val=f.val i
    rw [e.apply_symm_apply]
  · intro g
    apply Subtype.ext
    funext i
    change e.symm ⟨(e (g.val i)).val,_⟩=g.val i
    exact e.symm_apply_apply (g.val i)

open Classical in
theorem sum_crossoverOrderPatternFiber {k j : ℕ}
    (F : ∀ n : ℕ,(J→Fin n)→ℝ)
    (hF : ∀ {m n : ℕ} (e : Fin m ↪o Fin n) (f : J→Fin m),F n (e ∘ f)=F m f)
    (S : Finset (Fin k)) (hS : S.card=j) :
    (∑ f ∈ Finset.univ.filter (fun f : J→Fin k ↦ Finset.univ.image f=S),F k f)=
      ∑ g : {g : J→Fin j // Function.Surjective g},F j g.val := by
  classical
  let e := crossoverOrderPatternFiberEquiv (J:=J) S hS
  have hSubtype :
      (∑ f ∈ Finset.univ.filter (fun f : J→Fin k ↦ Finset.univ.image f=S),F k f)=
        ∑ f : {f : J→Fin k // Finset.univ.image f=S},F k f.val :=
    Finset.sum_subtype _ (fun _ ↦ by simp) _
  rw [hSubtype]
  apply Fintype.sum_equiv e
  intro f
  have h : f.val=(S.orderEmbOfFin hS) ∘ (e f).val := by
    have he := congrArg Subtype.val (e.symm_apply_apply f)
    exact he.symm
  rw [h,hF]

end NHBandPoisson
