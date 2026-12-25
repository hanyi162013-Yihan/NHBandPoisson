module

public import NHBandPoisson.OpenBox
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A sum of an ordinary path matrix with tridiagonal support splits
into its diagonal and its two directed bond sums. -/

@[expose] public section

namespace NHBandPoisson

variable {n : ℕ} {M : Type*} [AddCommMonoid M]

theorem sum_openTridiagonal_eq (B : Fin (n+1) → Fin (n+1) → M)
    (hB : ∀ i j, ¬OpenAdjacent i j → B i j=0) :
    (∑ i, ∑ j, B i j)=(∑ i, B i i)+(∑ e : Fin n, B e.castSucc e.succ)+
      ∑ e : Fin n, B e.succ e.castSucc := by
  let d (i : Fin (n+1)) := (i,i)
  let u (e : Fin n) := (e.castSucc,e.succ)
  let l (e : Fin n) := (e.succ,e.castSucc)
  let D := Finset.univ.image d
  let U := Finset.univ.image u
  let L := Finset.univ.image l
  let S := (Finset.univ : Finset (Fin (n+1) × Fin (n+1))).filter (fun p ↦ OpenAdjacent p.1 p.2)
  have hD (p : Fin (n+1) × Fin (n+1)) : p∈D ↔ p.1=p.2 := by
    constructor
    · rintro hp
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
      rfl
    · intro hp
      exact Finset.mem_image.mpr ⟨p.1,Finset.mem_univ _,Prod.ext rfl hp⟩
  have hU (p : Fin (n+1) × Fin (n+1)) : p∈U ↔ p.1.val+1=p.2.val := by
    constructor
    · rintro hp
      obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hp
      rfl
    · intro hp
      let e : Fin n := ⟨p.1.val,by have := p.2.isLt; omega⟩
      exact Finset.mem_image.mpr ⟨e,Finset.mem_univ _,Prod.ext (Fin.ext rfl) (Fin.ext hp)⟩
  have hL (p : Fin (n+1) × Fin (n+1)) : p∈L ↔ p.2.val+1=p.1.val := by
    constructor
    · rintro hp
      obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hp
      rfl
    · intro hp
      let e : Fin n := ⟨p.2.val,by have := p.1.isLt; omega⟩
      exact Finset.mem_image.mpr ⟨e,Finset.mem_univ _,Prod.ext (Fin.ext hp) (Fin.ext rfl)⟩
  have hS : S=D∪U∪L := by
    ext p
    simp only [Finset.mem_union,hD,hU,hL,or_assoc]
    change p∈S ↔ OpenAdjacent p.1 p.2
    exact ⟨fun hp ↦ (Finset.mem_filter.mp hp).2,fun hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩
  have hDU : Disjoint D U := by
    refine Finset.disjoint_left.mpr (fun {p} hp hq ↦ ?_)
    have h := congrArg Fin.val ((hD p).mp hp)
    have hh := (hU p).mp hq
    omega
  have hDUL : Disjoint (D∪U) L := by
    refine Finset.disjoint_left.mpr (fun {p} hp hq ↦ ?_)
    have hh := (hL p).mp hq
    rcases Finset.mem_union.mp hp with hp | hp
    · have h := congrArg Fin.val ((hD p).mp hp)
      omega
    · have h := (hU p).mp hp
      omega
  let f (p : Fin (n+1) × Fin (n+1)) := B p.1 p.2
  have hSupport : (∑ p∈S, f p)=∑ p, f p :=
    Finset.sum_subset (Finset.filter_subset _ _) (fun p _ hp ↦ hB p.1 p.2
      (fun h ↦ hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))
  rw [← Fintype.sum_prod_type f,← hSupport,hS,Finset.sum_union hDUL,Finset.sum_union hDU]
  have hDiag : (∑ p∈D, f p)=∑ i, B i i := by
    exact Finset.sum_image (fun i _ j _ h ↦ congrArg Prod.fst h)
  have hUpper : (∑ p∈U, f p)=∑ e : Fin n, B e.castSucc e.succ := by
    exact Finset.sum_image (fun i _ j _ h ↦ Fin.castSucc_injective _ (congrArg Prod.fst h))
  have hLower : (∑ p∈L, f p)=∑ e : Fin n, B e.succ e.castSucc := by
    exact Finset.sum_image (fun i _ j _ h ↦ Fin.castSucc_injective _ (congrArg Prod.snd h))
  rw [hDiag,hUpper,hLower]

end NHBandPoisson
