module

public import NHBandPoisson.JointOpenConstraintRelation
public import NHBandPoisson.OpenKernelRetainedRows
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! The aligned two-line Gaussian constraint has complex rank
twice the number of sites minus one. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

variable {W n : ℕ}

abbrev JointConstraintRows (W ℓ : ℕ) := Site W ℓ ⊕ Site W ℓ

abbrev JointConstraintColumns (W ℓ : ℕ) := Σ p : Site W ℓ, OpenKernelActive p

def jointOpenConstraintMatrix (l r : BandVector W (n+1)) :
    Matrix (JointConstraintRows W (n+1)) (JointConstraintColumns W (n+1)) ℂ :=
  Matrix.of fun i pq ↦
    i.elim (fun p ↦ if p=pq.1 then r pq.2.val else 0)
      (fun q ↦ if q=pq.2.val then l pq.1 else 0)

theorem jointOpenConstraintMatrix_transpose_mulVec
    (l r : BandVector W (n+1)) (z : JointConstraintRows W (n+1) → ℂ)
    (p : Site W (n+1)) (q : OpenKernelActive p) :
    ((jointOpenConstraintMatrix l r)ᵀ*ᵥz) ⟨p,q⟩=z (.inl p)*r q.val+l p*z (.inr q.val) := by
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_sum_type]
  simp only [Matrix.transpose_apply,jointOpenConstraintMatrix,Matrix.of_apply,Sum.elim_inl,
    Sum.elim_inr,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

def jointConstraintRedundancy (l r : BandVector W (n+1)) : JointConstraintRows W (n+1) → ℂ :=
  Sum.elim l (-r)

theorem ker_transpose_jointOpenConstraintMatrix_aligned
    (a : Fin W) (u t : Fin (n+1) → ℝ) (hu : ∀ i, 0<u i) (ht : ∀ i, 0<t i) :
    ((jointOpenConstraintMatrix (alignedVector a u) (alignedVector a t))ᵀ).mulVecLin.ker=
      Submodule.span ℂ {jointConstraintRedundancy (alignedVector a u) (alignedVector a t)} := by
  let l := alignedVector a u
  let r := alignedVector a t
  ext z
  rw [LinearMap.mem_ker,Submodule.mem_span_singleton]
  constructor
  · intro hz
    have h (p q : Site W (n+1)) (hpq : OpenAdjacent p.1 q.1) :
        z (.inl p)*r q+l p*z (.inr q)=0 := by
      rw [← jointOpenConstraintMatrix_transpose_mulVec l r z p ⟨q,hpq⟩]
      exact congrFun hz ⟨p,⟨q,hpq⟩⟩
    obtain ⟨c,hα,hβ⟩ := exists_scalar_jointOpenConstraintRelation a u t hu ht
      (fun p ↦ z (.inl p)) (fun q ↦ z (.inr q)) h
    refine ⟨c,?_⟩
    funext i
    cases i with
    | inl p => exact (congrFun hα p).symm
    | inr q =>
      have hq := congrFun hβ q
      change c*(-r q)=z (.inr q)
      rw [hq]
      change c*(-r q)=(-c)*r q
      ring
  · rintro ⟨c,rfl⟩
    funext i
    obtain ⟨p,q⟩ := i
    change ((jointOpenConstraintMatrix l r)ᵀ*ᵥ(c • jointConstraintRedundancy l r)) ⟨p,q⟩=0
    rw [jointOpenConstraintMatrix_transpose_mulVec]
    change (c*l p)*r q.val+l p*(c*(-r q.val))=0
    ring

theorem jointOpenConstraintMatrix_rank_aligned
    (a : Fin W) (u t : Fin (n+1) → ℝ) (hu : ∀ i, 0<u i) (ht : ∀ i, 0<t i) :
    (jointOpenConstraintMatrix (alignedVector a u) (alignedVector a t)).rank=2*(W*(n+1))-1 := by
  let l := alignedVector a u
  let r := alignedVector a t
  let A := jointOpenConstraintMatrix l r
  let z := jointConstraintRedundancy l r
  have hz : z≠0 := by
    intro hi
    have h := congrFun hi (.inl (0,a))
    change alignedVector a u (0,a)=0 at h
    have h' : (Real.sqrt (u 0):ℂ)=0 := by simpa [alignedVector] using h
    exact (Real.sqrt_pos_of_pos (hu 0)).ne' (Complex.ofReal_eq_zero.mp h')
  have h := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
  change Aᵀ.rank+Module.finrank ℂ Aᵀ.mulVecLin.ker=Module.finrank ℂ (JointConstraintRows W (n+1) → ℂ) at h
  rw [ker_transpose_jointOpenConstraintMatrix_aligned a u t hu ht,finrank_span_singleton hz,
    Matrix.rank_transpose,Module.finrank_fintype_fun_eq_card,Fintype.card_sum,card_site] at h
  change A.rank=_
  omega

end NHBandPoisson
