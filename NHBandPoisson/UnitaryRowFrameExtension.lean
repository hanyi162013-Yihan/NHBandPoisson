module

public import NHBandPoisson.UnitaryHaarSymmetries
public import Mathlib.Analysis.Matrix.Spectrum

/-! Every orthonormal complex row frame extends to a unitary matrix
with its prescribed rows at any injective set of row indices. -/

@[expose] public section

noncomputable section

open Function Set
open scoped Matrix ComplexConjugate InnerProductSpace

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def unitaryRowFrame (e : I ↪ J) (U : ComplexUnitary J) : Matrix I J ℂ :=
  fun i j ↦ U.val (e i) j

theorem continuous_unitaryRowFrame (e : I ↪ J) : Continuous (unitaryRowFrame e) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply j).comp ((continuous_apply (e i)).comp continuous_subtype_val)

theorem unitaryRowFrame_mul_conjTranspose (e : I ↪ J) (U : ComplexUnitary J) :
    unitaryRowFrame e U * (unitaryRowFrame e U)ᴴ = 1 := by
  ext i j
  have h := congrFun (congrFun (complexUnitary_mul_conjTranspose U) (e i)) (e j)
  simpa only [Matrix.mul_apply, unitaryRowFrame, Matrix.conjTranspose_apply, Matrix.one_apply, e.injective.eq_iff] using h

set_option maxHeartbeats 3000000 in
theorem exists_unitaryRowFrame_eq (e : I ↪ J) (R : Matrix I J ℂ) (hR : R * Rᴴ = 1) :
    ∃ U : ComplexUnitary J, unitaryRowFrame e U = R := by
  classical
  let E := EuclideanSpace ℂ J
  let v (i : I) : E := WithLp.toLp 2 (fun j ↦ conj (R i j))
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    have h := congrFun (congrFun hR i) j
    rw [PiLp.inner_apply]
    simp_rw [RCLike.inner_apply']
    change (∑ k, conj (conj (R i k)) * conj (R j k)) = _
    simp only [Complex.conj_conj]
    change (∑ k, R i k * star (R j k)) = _
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  let t := Equiv.ofInjective e e.injective
  let w (j : J) : E := if hj : j ∈ range e then v (t.symm ⟨j, hj⟩) else 0
  have hRestrict : (range e).domRestrict w = v ∘ t.symm := by
    funext j
    rcases j with ⟨j, hj⟩
    change w j = v (t.symm ⟨j, hj⟩)
    simp only [w, dif_pos hj]
  have hw : Orthonormal ℂ ((range e).domRestrict w) := by
    rw [hRestrict]
    exact hv.comp t.symm t.symm.injective
  obtain ⟨b, hb⟩ := hw.exists_orthonormalBasis_extension_of_card_eq (finrank_euclideanSpace (𝕜 := ℂ) (ι := J))
  have hVectors i : b (e i) = v i := by
    rw [hb (e i) (mem_range_self i)]
    simp [w, mem_range_self, t]
  let V := (EuclideanSpace.basisFun J ℂ).toBasis.toMatrix b.toBasis
  have hV : V ∈ Matrix.unitaryGroup J ℂ := (EuclideanSpace.basisFun J ℂ).toMatrix_orthonormalBasis_mem_unitary b
  let U : ComplexUnitary J := ⟨V, hV⟩
  refine ⟨U⁻¹, ?_⟩
  ext i j
  change conj (V j (e i)) = R i j
  have hEntry : V j (e i) = conj (R i j) := by
    unfold V
    rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis, hVectors]
    rfl
  rw [hEntry, Complex.conj_conj]

end NHBandPoisson
