module

public import NHBandPoisson.CrossoverPositiveShearPathWeight
public import NHBandPoisson.GinibreFramePrefixWeightDiagonal

/-! A positive triangular prefix and the next log diagonal path
determine the shear weight by a continuous transformation. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "B" => C(unitInterval,ℝ)

theorem isUnit_det_crossoverPositiveShearPathWeight (k : ℕ) (p : X[k]×unitInterval) :
    IsUnit (crossoverPositiveShearPathWeight k p).det := by
  obtain ⟨hTri,hDiag⟩ := crossoverPositiveShearPathWeight_lower_and_diag k p
  rw [Matrix.det_of_isLowerTriangular _ hTri]
  refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ h ↦ ?_)
  exact (lt_irrefl (0:ℝ)) (by
    have hi := hDiag i
    rw [h,Complex.zero_re] at hi
    exact hi)

def crossoverTriangularShearWeight (k : ℕ) (p : (X[k]×B)×unitInterval) : M[k] :=
  (Real.exp (p.1.2 p.2):ℂ) • (crossoverPositiveShearPathWeight k (p.1.1,p.2))⁻¹

theorem continuous_crossoverTriangularShearWeight (k : ℕ) :
    Continuous (crossoverTriangularShearWeight k) := by
  let A (p : (X[k]×B)×unitInterval) := crossoverPositiveShearPathWeight k (p.1.1,p.2)
  have hA : Continuous A := (continuous_crossoverPositiveShearPathWeight k).comp
    (continuous_fst.fst.prodMk continuous_snd)
  have hInv : Continuous (fun p ↦ (A p)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hp : (A p).det≠0 := (isUnit_det_crossoverPositiveShearPathWeight k (p.1.1,p.2)).ne_zero
    apply (continuousAt_matrix_inv (A p) ?_).comp (f:=A) hA.continuousAt
    rw [show (Ring.inverse : ℂ→ℂ)=Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hp
  exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_fst.snd.eval continuous_snd))).smul hInv

set_option maxHeartbeats 4400000 in
theorem crossoverTriangularShearWeight_lower_and_diag (k : ℕ)
    (p : (X[k]×B)×unitInterval) : (crossoverTriangularShearWeight k p).IsLowerTriangular ∧
      ∀ i,crossoverTriangularShearWeight k p i i=(Real.exp (p.1.2 p.2-p.1.1.1 p.2 i):ℂ) := by
  let A := crossoverPositiveShearPathWeight k (p.1.1,p.2)
  have hTri : A.IsLowerTriangular := (crossoverPositiveShearPathWeight_lower_and_diag k (p.1.1,p.2)).1
  have hDet : IsUnit A.det := isUnit_det_crossoverPositiveShearPathWeight k (p.1.1,p.2)
  let _ : Invertible A := ((Matrix.isUnit_iff_isUnit_det _).mpr hDet).invertible
  have hT : A⁻¹.IsLowerTriangular := Matrix.blockTriangular_inv_of_blockTriangular hTri
  refine ⟨fun i j hij ↦ ?_,fun i ↦ ?_⟩
  · unfold crossoverTriangularShearWeight
    rw [Matrix.smul_apply,hT hij,smul_zero]
  · let s := p.1.1.1 p.2 i
    let b := p.1.2 p.2
    have hD : A i i=(Real.exp s:ℂ) := by
      simp only [A,crossoverPositiveShearPathWeight,lt_irrefl,ite_false,ite_true,s]
    have hEq : (Real.exp s:ℂ)*A⁻¹ i i=1 := by
      rw [← hD,← ginibreLowerTriangular_mul_diag _ _ hTri hT,Matrix.mul_nonsing_inv _ hDet,Matrix.one_apply_eq]
    have hDiag : A⁻¹ i i=(Real.exp (-s):ℂ) := by
      apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero s))
      rw [hEq,← Complex.ofReal_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero,Complex.ofReal_one]
    change ((Real.exp b:ℂ) • A⁻¹) i i=(Real.exp (b-s):ℂ)
    rw [Matrix.smul_apply,smul_eq_mul,hDiag,← Complex.ofReal_mul,← Real.exp_add,sub_eq_add_neg]

def crossoverTriangularShearWeightPath (k : ℕ) (p : X[k]×B) : X[k] :=
  (⟨fun t i ↦ p.2 t-p.1.1 t i,continuous_pi fun i ↦ p.2.continuous.sub
    ((continuous_apply i).comp p.1.1.continuous)⟩,
   ⟨fun t ↦ crossoverTriangularShearWeight k (p,t),
    (continuous_crossoverTriangularShearWeight k).comp (continuous_const.prodMk continuous_id)⟩)

theorem continuous_crossoverTriangularShearWeightPath (k : ℕ) :
    Continuous (crossoverTriangularShearWeightPath k) := by
  apply Continuous.prodMk
  · apply ContinuousMap.continuous_of_continuous_uncurry
    apply continuous_pi
    intro i
    exact (continuous_fst.snd.eval continuous_snd).sub
      ((continuous_apply i).comp (continuous_fst.fst.fst.eval continuous_snd))
  · apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_crossoverTriangularShearWeight k

theorem crossoverPositiveShearPathWeight_triangularShearWeight (k : ℕ) (p : X[k]×B) (t : unitInterval) :
    crossoverPositiveShearPathWeight k (crossoverTriangularShearWeightPath k p,t)=
      crossoverTriangularShearWeight k (p,t) := by
  obtain ⟨hT,hD⟩ := crossoverTriangularShearWeight_lower_and_diag k (p,t)
  ext i j
  unfold crossoverPositiveShearPathWeight
  split_ifs with hLt hEq
  · exact (hT hLt).symm
  · subst j
    exact (hD i).symm
  · rfl

end NHBandPoisson
