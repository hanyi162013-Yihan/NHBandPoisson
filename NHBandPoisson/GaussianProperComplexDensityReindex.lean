module

public import NHBandPoisson.GaussianProperComplexDensity

/-! Reindexing a proper complex Gaussian preserves its pointwise density
under the corresponding permutation of real coordinates. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem gaussianProperComplexDensity_submatrix_equiv (e : I ≃ J)
    (S : Matrix J J ℂ) (x : EuclideanSpace ℝ (I × Fin 2)) :
    let f := e.prodCongr (Equiv.refl (Fin 2))
    let y := WithLp.toLp 2 (fun p ↦ x (f.symm p))
    gaussianProperComplexDensity (S.submatrix e e) x=gaussianProperComplexDensity S y := by
  intro f y
  have hc : gaussianProperComplexRealCovariance (S.submatrix e e) =
      (gaussianProperComplexRealCovariance S).submatrix f f := rfl
  have hCard := Fintype.card_congr e
  unfold gaussianProperComplexDensity
  rw [hCard,Matrix.det_submatrix_equiv_self,hc,Matrix.inv_submatrix_equiv]
  let B := (gaussianProperComplexRealCovariance S)⁻¹
  have hy (i : I × Fin 2) : y (f i)=x i := by change x (f.symm (f i))=_; rw [f.symm_apply_apply]
  have hQ : x ⬝ᵥ B.submatrix f f *ᵥ x=y ⬝ᵥ B *ᵥ y := by
    simp only [dotProduct,Matrix.mulVec,Matrix.submatrix_apply]
    rw [← Equiv.sum_comp f (fun j ↦ y j*(∑ p, B j p*y p))]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Equiv.sum_comp f (fun p ↦ B (f i) p*y p),hy]
    simp only [hy]
  rw [hQ]

end NHBandPoisson
