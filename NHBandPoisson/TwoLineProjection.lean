module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The orthogonal projection onto at most two lines fixes the two
vectors and has squared Frobenius norm at most two. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

theorem exists_projection_fixes_two {J : Type*} [Fintype J] (v w : J → ℂ) :
    ∃ P : Matrix J J ℂ, P *ᵥ v=v ∧ P *ᵥ w=w ∧ (∑ i, ∑ j, ‖P i j‖^2)≤2 := by
  classical
  let E := EuclideanSpace ℂ J
  let x (a : J → ℂ) : E := WithLp.toLp 2 a
  let T : Finset E := {x v,x w}
  let U := Submodule.span ℂ (T : Set E)
  let e := EuclideanSpace.basisFun J ℂ
  let b := stdOrthonormalBasis ℂ U
  let P : Matrix J J ℂ := fun i j ↦ (U.starProjection (e j)) i
  have hDim : Module.finrank ℂ U≤2 :=
    (finrank_span_finset_le_card T).trans (by
      unfold T
      exact (Finset.card_insert_le _ _).trans (by simp))
  have hRep (a : J → ℂ) : x a=∑ j, a j • e j := by
    conv_lhs => rw [← e.sum_repr (x a)]
    apply Finset.sum_congr rfl
    intro j _
    rw [EuclideanSpace.basisFun_repr]
  have hFix (a : J → ℂ) (ha : x a∈U) : P *ᵥ a=a := by
    funext i
    let ev : E →ₗ[ℂ] ℂ := PiLp.projₗ (𝕜 := ℂ) 2 (fun _ : J ↦ ℂ) i
    have hPr : ev (U.starProjection (x a))=ev (x a) :=
      congrArg ev (U.starProjection_eq_self_iff.mpr ha)
    have hExpansion : ev (U.starProjection (x a))=∑ j, a j*P i j := by
      rw [hRep a,map_sum,map_sum]
      simp only [map_smul,smul_eq_mul]
      rfl
    rw [hExpansion] at hPr
    change (∑ j, a j*P i j)=a i at hPr
    change (∑ j, P i j*a j)=a i
    simpa only [mul_comm] using hPr
  refine ⟨P,hFix v (Submodule.subset_span (by simp [T])),hFix w (Submodule.subset_span (by simp [T])),?_⟩
  have hColumn (j : J) :
      (∑ i, ‖P i j‖^2)=∑ k, ‖inner ℂ (b k : E) (e j)‖^2 := by
    rw [← EuclideanSpace.norm_sq_eq (U.starProjection (e j))]
    change ‖U.orthogonalProjectionOnto (e j)‖^2=_
    rw [← b.sum_sq_norm_inner_right (U.orthogonalProjectionOnto (e j))]
    apply Finset.sum_congr rfl
    intro k _
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  calc
    _ = ∑ j, ∑ i, ‖P i j‖^2 := Finset.sum_comm
    _ = ∑ j, ∑ k, ‖inner ℂ (b k : E) (e j)‖^2 := Finset.sum_congr rfl (fun j _ ↦ hColumn j)
    _ = ∑ k, ∑ j, ‖inner ℂ (b k : E) (e j)‖^2 := Finset.sum_comm
    _ = ∑ k, ‖(b k : E)‖^2 := Finset.sum_congr rfl (fun k _ ↦ e.sum_sq_norm_inner_left _)
    _ = (Module.finrank ℂ U:ℝ) := by
      have hNorm (k : Fin (Module.finrank ℂ U)) : ‖(b k : E)‖=1 := b.orthonormal.norm_eq_one k
      simp [hNorm]
    _ ≤ 2 := by exact_mod_cast hDim

end NHBandPoisson
