module

public import NHBandPoisson.SchurFlagChartDirections
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! The differentiable Schur constraint in a fixed adapted frame, and
the actual Jacobian at the base flag. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k m : ℕ}

def schurFlagChartResidual
    (A : Matrix (Fin k) (Fin k) ℂ) (H : Matrix (Fin k) (Fin m) ℂ) (D : Matrix (Fin m) (Fin m) ℂ)
    (x : SchurFlagChartCoordinates k m) : SchurFlagChartCoordinates k m :=
  let B := schurFlagLowerDirection k m x
  let Y := schurFlagComplementDirection k m x
  let T := schurFlagUpperDirection k m x
  schurFlagResidualReadout k m (A * (1 + B) + H * Y - (1 + B) * (A + T),
    D * Y - Y * (A + T))

def schurFlagChartLinearization
    (A : Matrix (Fin k) (Fin k) ℂ) (H : Matrix (Fin k) (Fin m) ℂ)
    (D : Matrix (Fin m) (Fin m) ℂ) :
    SchurFlagChartCoordinates k m →ₗ[ℂ] SchurFlagChartCoordinates k m :=
  let B := schurFlagLowerDirection k m
  let Y := schurFlagComplementDirection k m
  let T := schurFlagUpperDirection k m
  let U := (mulLeftLinearMap (Fin k) ℂ A).comp B -
    (mulRightLinearMap (Fin k) ℂ A).comp B +
    (mulLeftLinearMap (Fin k) ℂ H).comp Y - T
  let V := (mulLeftLinearMap (Fin k) ℂ D).comp Y -
    (mulRightLinearMap (Fin m) ℂ A).comp Y
  (schurFlagResidualReadout k m).comp (U.prod V)

theorem schurFlagChartLinearization_apply
    (A : Matrix (Fin k) (Fin k) ℂ) (H : Matrix (Fin k) (Fin m) ℂ)
    (D : Matrix (Fin m) (Fin m) ℂ) (x : SchurFlagChartCoordinates k m) :
    schurFlagChartLinearization A H D x =
      schurFlagResidualReadout k m
        (A * schurFlagLowerDirection k m x - schurFlagLowerDirection k m x * A +
          H * schurFlagComplementDirection k m x - schurFlagUpperDirection k m x,
          D * schurFlagComplementDirection k m x - schurFlagComplementDirection k m x * A) := rfl

private theorem hasFDerivAt_bilinear_linear_zero {E F G K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    (B : F →L[ℂ] G →L[ℂ] K) (P : E →L[ℂ] F) (Q : E →L[ℂ] G) :
    HasFDerivAt (fun x ↦ B (P x) (Q x)) (0 : E →L[ℂ] K) 0 := by
  have h := B.hasFDerivAt_of_bilinear (P.hasFDerivAt (x := 0)) (Q.hasFDerivAt (x := 0))
  have he : B.precompR E (P 0) Q + B.precompL E P (Q 0) = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    change B (P 0) (Q v) + B (P v) (Q 0) = 0
    simp
  rwa [he] at h

private theorem hasFDerivAt_matrix_mul_linear_zero {E l n p : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype l] [Fintype n] [Fintype p]
    (P : E →ₗ[ℂ] Matrix l n ℂ) (Q : E →ₗ[ℂ] Matrix n p ℂ) :
    HasFDerivAt (fun x ↦ P x * Q x) (0 : E →L[ℂ] Matrix l p ℂ) 0 := by
  have h := hasFDerivAt_bilinear_linear_zero
    (mulLinearMap (l := l) (m := n) (n := p) (A := ℂ) ℂ).toContinuousBilinearMap
    P.toContinuousLinearMap Q.toContinuousLinearMap
  exact h

set_option maxHeartbeats 1500000 in
theorem hasFDerivAt_schurFlagChartResidual
    (A : Matrix (Fin k) (Fin k) ℂ) (H : Matrix (Fin k) (Fin m) ℂ)
    (D : Matrix (Fin m) (Fin m) ℂ) :
    HasFDerivAt (schurFlagChartResidual A H D)
      (schurFlagChartLinearization A H D).toContinuousLinearMap 0 := by
  let B := schurFlagLowerDirection k m
  let Y := schurFlagComplementDirection k m
  let T := schurFlagUpperDirection k m
  let R := (schurFlagResidualReadout k m).toContinuousLinearMap
  have hBT := hasFDerivAt_matrix_mul_linear_zero B T
  have hYT := hasFDerivAt_matrix_mul_linear_zero Y T
  have hQ : HasFDerivAt (fun x ↦ R (B x * T x, Y x * T x))
      (0 : SchurFlagChartCoordinates k m →L[ℂ] SchurFlagChartCoordinates k m) 0 := by
    have hP : HasFDerivAt (fun x ↦ (B x * T x, Y x * T x))
        (0 : SchurFlagChartCoordinates k m →L[ℂ]
          (Matrix (Fin k) (Fin k) ℂ × Matrix (Fin m) (Fin k) ℂ)) 0 := by
      convert hBT.prodMk hYT using 1 <;> rfl
    have hR : HasFDerivAt (fun x ↦ R x) R
        ((B 0 * T 0, Y 0 * T 0)) := R.hasFDerivAt
    have h := hR.comp 0 hP
    have he : R.comp (0 : SchurFlagChartCoordinates k m →L[ℂ]
        (Matrix (Fin k) (Fin k) ℂ × Matrix (Fin m) (Fin k) ℂ)) = 0 :=
      ContinuousLinearMap.comp_zero R
    convert h using 1 <;> first | rfl | exact he.symm
  have hF := (schurFlagChartLinearization A H D).toContinuousLinearMap.hasFDerivAt (x := 0)
  convert hF.sub hQ using 1
  · funext x
    change schurFlagChartResidual A H D x =
      schurFlagChartLinearization A H D x - schurFlagResidualReadout k m (B x * T x, Y x * T x)
    rw [schurFlagChartResidual,schurFlagChartLinearization_apply,← map_sub]
    congr 1
    apply Prod.ext
    · change A * (1 + B x) + H * Y x - (1 + B x) * (A + T x) =
        A * B x - B x * A + H * Y x - T x - B x * T x
      simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul]
      abel
    · change D * Y x - Y x * (A + T x) = D * Y x - Y x * A - Y x * T x
      rw [Matrix.mul_add]
      abel
  · simp

def schurFlagChartJacobian
    (A : Matrix (Fin k) (Fin k) ℂ) (H : Matrix (Fin k) (Fin m) ℂ) (D : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (SchurFlagChartIndex k m) (SchurFlagChartIndex k m) ℂ :=
  LinearMap.toMatrix' (schurFlagChartLinearization A H D)

@[simp] theorem schurFlagChartJacobian_apply
    (A : Matrix (Fin k) (Fin k) ℂ) (H : Matrix (Fin k) (Fin m) ℂ)
    (D : Matrix (Fin m) (Fin m) ℂ) (i j : SchurFlagChartIndex k m) :
    schurFlagChartJacobian A H D i j =
      schurFlagChartLinearization A H D (Pi.single j 1) i :=
  LinearMap.toMatrix'_apply _ _ _

private theorem flagUpperEntry_eq_iff {p q : FlagUpperEntry k} :
    p = q ↔ p.1 = q.1 ∧ p.2.val = q.2.val := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · rcases p with ⟨j,i,hi⟩
    rcases q with ⟨l,r,hr⟩
    rintro ⟨(hjl : j = l),(hir : i = r)⟩
    subst l
    subst r
    rfl

set_option maxHeartbeats 2000000 in
theorem schurFlagChartJacobian_eq
    (A : Matrix (Fin k) (Fin k) ℂ) (H : Matrix (Fin k) (Fin m) ℂ) (D : Matrix (Fin m) (Fin m) ℂ) :
    let J := schurFlagChartJacobian A H D
    J = schurFlagDerivative A D
      (J.submatrix (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr)) (J.submatrix Sum.inr Sum.inl) := by
  intro J
  ext ((i | i) | i) ((j | j) | j)
  · rw [schurFlagDerivative,fromBlocks_apply₁₁,fromBlocks_apply₁₁]
    simp only [J,schurFlagChartJacobian_apply,schurFlagChartLinearization_apply,
      schurFlagLowerDirection_single_lower,schurFlagComplementDirection_single_lower,
      schurFlagUpperDirection_single_lower,Matrix.mul_zero,add_zero,sub_zero]
    change (A * Matrix.single j.2.val j.1 (1:ℂ) - Matrix.single j.2.val j.1 (1:ℂ) * A) i.2.val i.1 =
      (if j.1 = i.1 then A i.2.val j.2.val else 0) -
      (if j.2.val = i.2.val then A j.1 i.1 else 0)
    by_cases h₁ : j.1 = i.1 <;> by_cases h₂ : j.2.val = i.2.val <;>
      simp [h₁,h₂,Ne.symm,Matrix.sub_apply]
  · rfl
  · rw [schurFlagDerivative,fromBlocks_apply₁₂]
    simp only [J,schurFlagChartJacobian_apply,schurFlagChartLinearization_apply,
      schurFlagLowerDirection_single_upper,schurFlagComplementDirection_single_upper,
      schurFlagUpperDirection_single_upper,Matrix.mul_zero,Matrix.zero_mul,sub_self,add_zero,zero_sub]
    change (-Matrix.single j.2.val j.1 (1:ℂ)) i.2.val i.1 = 0
    by_cases h : i.1 = j.1
    · have hne : i.2.val ≠ j.2.val := by
        intro h'
        have hi : i.1 < i.2.val := i.2.property
        have hj : j.2.val ≤ j.1 := j.2.property
        exact (not_lt_of_ge hj) (lt_of_le_of_lt h.symm.le (lt_of_lt_of_le hi h'.le))
      simp [Matrix.single_apply_of_row_ne hne.symm]
    · simp [Matrix.single_apply_of_col_ne _ _ (Ne.symm h)]
  · rw [schurFlagDerivative,fromBlocks_apply₁₁,fromBlocks_apply₂₁]
    simp [J,schurFlagChartJacobian_apply,schurFlagChartLinearization_apply,schurFlagResidualReadout,
      schurFlagComplementDirection_single_lower]
  · rw [schurFlagDerivative,fromBlocks_apply₁₁,fromBlocks_apply₂₂]
    simp only [J,schurFlagChartJacobian_apply,schurFlagChartLinearization_apply,
      schurFlagLowerDirection_single_complement,schurFlagComplementDirection_single_complement,
      schurFlagUpperDirection_single_complement]
    change (D * Matrix.single j.2 j.1 (1:ℂ) - Matrix.single j.2 j.1 (1:ℂ) * A) i.2 i.1 =
      (if j.1 = i.1 then D i.2 j.2 else 0) - (if j.2 = i.2 then A j.1 i.1 else 0)
    by_cases h₁ : j.1 = i.1 <;> by_cases h₂ : j.2 = i.2 <;>
      simp [h₁,h₂,Ne.symm,Matrix.sub_apply]
  · rw [schurFlagDerivative,fromBlocks_apply₁₂]
    simp [J,schurFlagChartJacobian_apply,schurFlagChartLinearization_apply,schurFlagResidualReadout,
      schurFlagComplementDirection_single_upper]
  · rfl
  · rfl
  · rw [schurFlagDerivative,fromBlocks_apply₂₂]
    simp only [J,schurFlagChartJacobian_apply,schurFlagChartLinearization_apply,
      schurFlagLowerDirection_single_upper,schurFlagComplementDirection_single_upper,
      schurFlagUpperDirection_single_upper,Matrix.mul_zero,Matrix.zero_mul,sub_self,add_zero,zero_sub]
    change (-Matrix.single j.2.val j.1 (1:ℂ)) i.2.val i.1 = (-(1 : Matrix (FlagUpperEntry k) _ ℂ)) i j
    rw [Matrix.neg_apply,Matrix.neg_apply]
    by_cases he : i = j
    · subst j
      simp
    · rw [Matrix.one_apply_ne he]
      by_cases h₁ : i.1 = j.1
      · have h₂ : i.2.val ≠ j.2.val := fun h ↦ he (flagUpperEntry_eq_iff.mpr ⟨h₁,h⟩)
        simp [Matrix.single_apply_of_row_ne h₂.symm]
      · simp [Matrix.single_apply_of_col_ne _ _ (Ne.symm h₁)]

theorem abs_det_fderiv_schurFlagChartResidual
    (A : Matrix (Fin k) (Fin k) ℂ) (H : Matrix (Fin k) (Fin m) ℂ) (D : Matrix (Fin m) (Fin m) ℂ)
    (hA : A.IsUpperTriangular) :
    |(fderiv ℝ (schurFlagChartResidual A H D) 0).det| =
      ‖(Matrix.vandermonde fun i ↦ A i i).det‖^2 *
        ∏ j : Fin k, ‖(D - A j j • (1 : Matrix (Fin m) (Fin m) ℂ)).det‖^2 := by
  rw [(hasFDerivAt_schurFlagChartResidual A H D).restrictScalars ℝ |>.fderiv]
  change |LinearMap.det ((schurFlagChartLinearization A H D).restrictScalars ℝ)| = _
  have hJ : (schurFlagChartJacobian A H D).toLin' = schurFlagChartLinearization A H D :=
    Matrix.toLin'_toMatrix' _
  rw [← hJ,schurFlagChartJacobian_eq A H D]
  exact schurFlagDerivative_abs_det_restrictScalars A D hA _ _

end NHBandPoisson
