module

public import NHBandPoisson.SchurFlagGaussianFrameChart

/-! The normalized affine frame lies in the unitary orbit of the standard
flag after an invertible upper-triangular change of columns. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise BigOperators

namespace NHBandPoisson

variable {k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "E" => SchurFlagChartCoordinates k m

def schurFlagUnitaryColumns (U : ComplexUnitary R) : Matrix R (Fin k) ℂ :=
  U.val.submatrix id Sum.inl

theorem schurFlagUnitaryColumns_gram (U : ComplexUnitary R) :
    (schurFlagUnitaryColumns U)ᴴ * schurFlagUnitaryColumns U = 1 := by
  ext i j
  have h := congrArg (fun A : Matrix R R ℂ ↦ A (Sum.inl i) (Sum.inl j))
    (complexUnitary_conjTranspose_mul U)
  have he : (1 : Matrix R R ℂ) (Sum.inl i) (Sum.inl j) = (1 : Matrix (Fin k) (Fin k) ℂ) i j := by
    by_cases hij : i = j <;> simp [Matrix.one_apply,hij]
  exact h.trans he

set_option maxHeartbeats 1300000 in
theorem exists_schurFlagOrthonormalFrame (x : E) :
    ∃ U : ComplexUnitary R, ∃ T : Matrix (Fin k) (Fin k) ℂ,
      T.IsUpperTriangular ∧ T.det ≠ 0 ∧
        schurFlagUnitaryColumns U * T = schurFlagLocalFrame x := by
  let d : R ≃ Fin (k+m) := finSumFinEquiv
  let M := (schurFlagChangeFrame x).submatrix d.symm d.symm
  have hM : M.det ≠ 0 := by
    rw [show M = (schurFlagChangeFrame x).submatrix d.symm d.symm from rfl,
      Matrix.det_submatrix_equiv_self,det_schurFlagChangeFrame]
    exact one_ne_zero
  obtain ⟨U,T,hUT,hT,hDet⟩ := exists_unitary_upper_factor M hM
  let U₀ : Matrix R R ℂ := U.val.submatrix d d
  let T₀ : Matrix (Fin k) (Fin k) ℂ := T.submatrix (d ∘ Sum.inl) (d ∘ Sum.inl)
  have hU₀ : U₀ * U₀ᴴ = 1 := by
    change (U.val.submatrix d d) * (U.val.submatrix d d)ᴴ = 1
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,complexUnitary_mul_conjTranspose]
    ext i j
    simp [Matrix.one_apply]
  let U' : ComplexUnitary R := ⟨U₀,Matrix.mem_unitaryGroup_iff.mpr hU₀⟩
  have hT₀ : T₀.IsUpperTriangular := by
    intro i j h
    apply hT
    change (d (Sum.inl j)).val < (d (Sum.inl i)).val
    exact h
  have hT₀Det : T₀.det ≠ 0 :=
    hT₀.det_ne_zero_iff.mpr (fun j ↦ hT.det_ne_zero_iff.mp hDet (d (Sum.inl j)))
  refine ⟨U',T₀,hT₀,hT₀Det,?_⟩
  have hProd : U₀ * T.submatrix d d = schurFlagChangeFrame x := by
    rw [show U₀ = U.val.submatrix d d from rfl,Matrix.submatrix_mul_equiv, hUT]
    rw [show M = (schurFlagChangeFrame x).submatrix d.symm d.symm from rfl, Matrix.submatrix_submatrix]
    simp
  ext i j
  have hh := congrArg (fun A : Matrix R R ℂ ↦ A i (Sum.inl j)) hProd
  have hFrame : schurFlagChangeFrame x i (Sum.inl j) = schurFlagLocalFrame x i j := by
    cases i <;> rfl
  rw [hFrame] at hh
  rw [Matrix.mul_apply,Fintype.sum_sum_type] at hh
  have hr : (∑ r : Fin m, U₀ i (Sum.inr r) * T.submatrix d d (Sum.inr r) (Sum.inl j)) = 0 := by
    apply Finset.sum_eq_zero
    intro r _
    change U₀ i (Sum.inr r) * T (d (Sum.inr r)) (d (Sum.inl j)) = 0
    rw [hT (show (d (Sum.inl j)).val < (d (Sum.inr r)).val from
      lt_of_lt_of_le j.isLt (Nat.le_add_right k r.val)), mul_zero]
  rw [hr,add_zero] at hh
  exact hh

theorem schurFlagUnitaryColumns_prefix_gram (U : ComplexUnitary R) (j : Fin k) :
    let Q := (schurFlagUnitaryColumns U).submatrix id (flagPrefixIndex j)
    Qᴴ * Q = 1 := by
  intro Q
  ext a b
  have h := congrArg (fun M : Matrix (Fin k) (Fin k) ℂ ↦ M (flagPrefixIndex j a) (flagPrefixIndex j b))
    (schurFlagUnitaryColumns_gram U)
  have he : (1 : Matrix (Fin k) (Fin k) ℂ) (flagPrefixIndex j a) (flagPrefixIndex j b) =
      (1 : Matrix (Fin (j.val+1)) (Fin (j.val+1)) ℂ) a b := by
    by_cases hab : a = b
    · subst b
      simp
    · rw [Matrix.one_apply_ne (fun h ↦ hab ((flagPrefixIndex j).injective h)),
        Matrix.one_apply_ne hab]
  exact h.trans he

end NHBandPoisson
