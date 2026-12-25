module

public import NHBandPoisson.PoissonDirectionGenerator
public import NHBandPoisson.RevisedCoreCommonBasis

/-! Orthonormalize the reference columns, then diagonalize the Gram matrix of
their restrictions to the homogeneous rows. The resulting basis can depend
on the exterior sample, since all Gaussian integration is done for fixed
exterior data. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n L : ℕ}

variable {m : ℕ} {p : Fin (m+1)} {a : Fin n} {i : Site W n}


open scoped ComplexOrder ComplexConjugate
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq J]

theorem directionTotal_gram (C : Matrix K J ℂ) (s : J → ℝ)
    (h : Cᴴ*C = Matrix.diagonal (fun j ↦ (s j : ℂ))) (v : J → ℂ) :
    directionTotal (C *ᵥ v) = ∑ j, s j * ‖v j‖^2 := by
  apply Complex.ofReal_injective
  rw [directionTotal,← sum_mul_conj_eq_norm_sq]
  change (C *ᵥ v) ⬝ᵥ star (C *ᵥ v) = _
  rw [dotProduct_comm,Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,h,
    Complex.ofReal_sum,dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mulVec_diagonal,Pi.star_apply,Complex.star_def,Complex.ofReal_mul,
    Complex.ofReal_pow,← Complex.mul_conj']
  ring

theorem direction_frame_exists (B : Matrix I J ℂ) (hi : Function.Injective B.mulVec)
    (r : K → I) :
    ∃ (V : Matrix I J ℂ) (s : J → ℝ),
      Vᴴ*V = 1 ∧ (∀ j,0 ≤ s j) ∧
      (∀ v, directionTotal (fun k ↦ (V *ᵥ v) (r k)) = ∑ j, s j * ‖v j‖^2) ∧
      ∀ u, ∃ v, B *ᵥ u = V *ᵥ v := by
  classical
  have hB := ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.PosDef.conjTranspose_mul_self B hi).isUnit).ne_zero
  obtain ⟨Q,T,hQ,hT,_,_⟩ := exists_orthonormal_column_factor B hB
  let C := Q.submatrix r id
  let h := Matrix.posSemidef_conjTranspose_mul_self C
  let H := h.isHermitian
  let U : ComplexUnitary J := H.eigenvectorUnitary
  let V := Q * U.val
  have hV : Vᴴ * V = 1 := by
    rw [show V = Q * U.val from rfl,Matrix.conjTranspose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc Qᴴ,hQ,Matrix.one_mul,complexUnitary_conjTranspose_mul]
  refine ⟨V,H.eigenvalues,hV,h.eigenvalues_nonneg,?_,?_⟩
  · intro v
    have hm : V.submatrix r id = C * U.val := rfl
    have hd : (V.submatrix r id)ᴴ * (V.submatrix r id) =
        Matrix.diagonal (fun j ↦ (H.eigenvalues j : ℂ)) := by
      rw [hm,Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc U.valᴴ]
      simpa only [Unitary.conjStarAlgAut_star_apply,Matrix.star_eq_conjTranspose,U,
        Function.comp_def] using! H.conjStarAlgAut_star_eigenvectorUnitary
    exact directionTotal_gram _ _ hd v
  · intro u
    refine ⟨U.valᴴ *ᵥ (T *ᵥ u),?_⟩
    unfold V
    rw [Matrix.mulVec_mulVec _ (Q * U.val) U.valᴴ,Matrix.mul_assoc,
      complexUnitary_mul_conjTranspose,Matrix.mul_one,Matrix.mulVec_mulVec,hT]

def directionScale (W : ℕ) : ℂ := Real.sqrt (3 * (W:ℝ))

theorem directionScale_sq (W : ℕ) : ‖directionScale W‖^2 = 3*(W:ℝ) := by
  rw [directionScale,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity)]

def DirectionRows.shift (R : DirectionRows i a p) (w : ℂ)
    (V : Matrix (RevisedCoreIndex W a) (Fin (m+1)) ℂ) : DirectionArray p :=
  (-(directionScale W * w)) • V.submatrix R.center id

theorem DirectionRows.shift_total (R : DirectionRows i a p) (w : ℂ)
    (V : Matrix (RevisedCoreIndex W a) (Fin (m+1)) ℂ) (v : Fin (m+1) → ℂ) :
    directionTotal (R.shift w V *ᵥ v) =
      3 * W * ‖w‖^2 * directionTotal (fun j ↦ (V *ᵥ v) (R.center j)) := by
  rw [shift,Matrix.smul_mulVec]
  simp only [directionTotal,Pi.smul_apply,norm_smul,norm_neg,norm_mul,mul_pow,
    directionScale_sq,Finset.mul_sum]
  rfl

end NHBandPoisson

