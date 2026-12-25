module

public import NHBandPoisson.DenseGaussianInverseMoment
public import NHBandPoisson.MatrixSquareMassProducts

/-! The uniform dense inverse bound on a block in its ordinary coordinates. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

def oneBlockSiteEquiv (W : ℕ) : Fin W ≃ Site W 1 where
  toFun j := (0,j)
  invFun j := j.2
  left_inv _ := rfl
  right_inv _ := Prod.ext (Subsingleton.elim _ _) rfl

theorem matrixSquareMass_submatrix_equiv {I J I' J' : Type*} [Fintype I] [Fintype J]
    [Fintype I'] [Fintype J'] (A : Matrix I' J' ℂ) (e : I ≃ I') (f : J ≃ J') :
    matrixSquareMass (A.submatrix e f)=matrixSquareMass A := by
  unfold matrixSquareMass
  calc
    _ = ∑ j : J, ∑ i : I', ‖A i (f j)‖^2 := Finset.sum_congr rfl
      (fun j _ ↦ Equiv.sum_comp e (fun i ↦ ‖A i (f j)‖^2))
    _ = _ := Equiv.sum_comp f (fun j ↦ ∑ i : I', ‖A i j‖^2)

theorem lintegral_denseDiagonalInverseBlock_le {w W : ℕ} (hw : 0<w)
    (M : Matrix (Fin W) (Fin W) ℂ) {p : ℝ} (hp : 0<p) (hp' : p<1) :
    (∫⁻ Y, ENNReal.ofReal ((matrixSquareMass (M+extractBlock Y 0 0)⁻¹)^p) ∂denseBoxLaw w W 1) ≤
      (W : ℝ≥0∞)*ENNReal.ofReal ((1+(1-p)⁻¹)*(3*(w : ℝ))^p) := by
  let e := oneBlockSiteEquiv W
  let N := M.submatrix e.symm e.symm
  have h (Y : BandMatrix W 1) : M+extractBlock Y 0 0=(N+Y).submatrix e e := by
    ext i j
    rfl
  have hb := lintegral_denseShiftedInverseSquareMoment_le hw N hp hp'
  have hEq (Y : BandMatrix W 1) : matrixSquareMass (M+extractBlock Y 0 0)⁻¹=matrixSquareMass (N+Y)⁻¹ := by
    rw [h,Matrix.inv_submatrix_equiv,matrixSquareMass_submatrix_equiv]
  simp_rw [hEq]
  simpa [Site] using hb

end NHBandPoisson
