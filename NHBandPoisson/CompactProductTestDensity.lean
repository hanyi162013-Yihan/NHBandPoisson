module

public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Analysis.Complex.Basic

/-! Products of continuous coordinate tests span a dense subspace of
the continuous functions of a finite compact product. -/

@[expose] public noncomputable section

open Filter Set Topology
open scoped BigOperators

namespace NHBandPoisson

variable {I G : Type*} [Fintype I] [TopologicalSpace G]

def compactProductCoordinateTests (I G : Type*) [Fintype I] [TopologicalSpace G] :
    Submonoid C(I→G,ℂ) where
  carrier := {f | ∃ g : I→C(G,ℂ),∀ x,f x=∏ i,g i (x i)}
  one_mem' := ⟨fun _ ↦ 1,fun _ ↦ by simp⟩
  mul_mem' := by
    rintro f h ⟨g,hg⟩ ⟨a,ha⟩
    refine ⟨fun i ↦ g i*a i,fun x ↦ ?_⟩
    simp only [ContinuousMap.mul_apply,hg,ha,Finset.prod_mul_distrib]

theorem star_mem_compactProductCoordinateTests {f : C(I→G,ℂ)}
    (hf : f∈compactProductCoordinateTests I G) : star f∈compactProductCoordinateTests I G := by
  obtain ⟨g,hg⟩ := hf
  refine ⟨fun i ↦ star (g i),fun x ↦ ?_⟩
  simp only [ContinuousMap.star_apply,hg,star_prod]

theorem compactProductCoordinateTests_comp_eval (i : I) (f : C(G,ℂ)) :
    f.comp ⟨fun x : I→G ↦ x i,continuous_apply i⟩∈compactProductCoordinateTests I G := by
  classical
  let g (j : I) : C(G,ℂ) := if j=i then f else 1
  refine ⟨g,fun x ↦ ?_⟩
  change f (x i)=∏ j,g j (x j)
  rw [Finset.prod_eq_single i]
  · simp [g]
  · intro j _ hj
    simp [g,hj]
  · simp

set_option maxHeartbeats 11000000 in
theorem dense_compactProductCoordinateTests_span (I G : Type*) [Fintype I] [MetricSpace G] [CompactSpace G] :
    Dense (Submodule.span ℂ (compactProductCoordinateTests I G : Set C(I→G,ℂ)) : Set C(I→G,ℂ)) := by
  let S := (compactProductCoordinateTests I G : Set C(I→G,ℂ))
  let A := StarAlgebra.adjoin ℂ S
  have hStar : S∪star S=S := by
    refine union_eq_left.mpr ?_
    intro f hf
    change star f∈compactProductCoordinateTests I G at hf
    change f∈compactProductCoordinateTests I G
    simpa only [star_star] using (star_mem_compactProductCoordinateTests hf)
  have hA : A.SeparatesPoints := by
    intro u v huv
    by_contra! h
    apply huv
    funext i
    let f : C(G,ℂ) := ⟨fun x ↦ (dist x (u i):ℂ),
      Complex.continuous_ofReal.comp (continuous_id.dist continuous_const)⟩
    let F := f.comp ⟨fun x : I→G ↦ x i,continuous_apply i⟩
    have hF : F∈A := StarAlgebra.subset_adjoin _ _ (compactProductCoordinateTests_comp_eval i f)
    have hh := h F ⟨F,hF,rfl⟩
    change (dist (u i) (u i):ℂ)=(dist (v i) (u i):ℂ) at hh
    rw [dist_self,Complex.ofReal_zero] at hh
    exact (dist_eq_zero.mp (Complex.ofReal_eq_zero.mp hh.symm)).symm
  have hDense := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hA
  have hSpan : A.toSubmodule=Submodule.span ℂ S := by
    change A.toSubalgebra.toSubmodule=_
    rw [StarAlgebra.adjoin_toSubalgebra,hStar,Algebra.adjoin_eq_span,Submonoid.closure_eq]
  change Dense (Submodule.span ℂ S:Set C(I→G,ℂ))
  rw [← hSpan]
  intro f
  change f∈(A.topologicalClosure : Set C(I→G,ℂ))
  rw [hDense]
  trivial

end NHBandPoisson
