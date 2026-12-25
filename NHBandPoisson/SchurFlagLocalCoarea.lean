module

public import NHBandPoisson.SchurFlagMovingPivot

/-! The weighted area formula on a regular affine Schur flag chart.
The pointwise weight is the Vandermonde and complementary determinant
divided by the Gaussian row pivot determinants. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.Elementwise BigOperators ENNReal

namespace NHBandPoisson

variable {k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "E" => SchurFlagChartCoordinates k m

def schurFlagMovingAdaptedMatrix
    (q : R → Fin k ↪ R) (U X : Matrix R R ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (x : E) : Matrix R R ℂ :=
  let U' := U * schurFlagChangeFrame x
  U'⁻¹ * schurFlagPivotCompletedMatrix q U X A x * U'

theorem schurFlagMovingAdaptedMatrix_eq_fromBlocks
    (q : R → Fin k ↪ R) (U X : Matrix R R ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (x : E) (hU : ‖U.det‖ = 1)
    (hx : ∀ r, (schurFlagRowPivotBlock q (U * schurFlagLocalFrame x) r).det ≠ 0) :
    let M := schurFlagMovingAdaptedMatrix q U X A x
    M = Matrix.fromBlocks (A + schurFlagUpperDirection k m x) M.toBlocks₁₂ 0 M.toBlocks₂₂ := by
  intro M
  let U' := U * schurFlagChangeFrame x
  let X' := schurFlagPivotCompletedMatrix q U X A x
  let A' := A + schurFlagUpperDirection k m x
  let I : Matrix R (Fin k) ℂ := Matrix.fromRows 1 0
  have hU' : ‖U'.det‖ = 1 := by simp [U',Matrix.det_mul,hU]
  have hunit : IsUnit U'.det :=
    isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mp (hU'.trans_ne one_ne_zero))
  have hFrame : U' * I = U * schurFlagLocalFrame x := by
    have h := schurFlagChangeFrame_mul_localFrame_recenter x 0
    simp only [map_zero,add_zero,schurFlagLocalFrame_zero] at h
    change (U * schurFlagChangeFrame x) * I = _
    rw [Matrix.mul_assoc,show schurFlagChangeFrame x * I = _ from h]
  have hInv : X' * (U' * I) = (U' * I) * A' := by
    rw [hFrame]
    exact schurFlagPivotCompletedMatrix_invariant q U X A x hx
  have hM : M * I = I * A' := by
    change (U'⁻¹ * X' * U') * I = I * A'
    calc
      _ = U'⁻¹ * (X' * (U' * I)) := by simp only [Matrix.mul_assoc]
      _ = U'⁻¹ * ((U' * I) * A') := by rw [hInv]
      _ = _ := by
        rw [← Matrix.mul_assoc U'⁻¹ (U' * I),← Matrix.mul_assoc U'⁻¹ U',
          Matrix.nonsing_inv_mul _ hunit,Matrix.one_mul]
  have hRead : Matrix.fromRows M.toBlocks₁₁ M.toBlocks₂₁ = Matrix.fromRows A' 0 := by
    conv at hM => lhs; rw [← Matrix.fromBlocks_toBlocks M]
    simpa only [I,Matrix.fromBlocks_mul_fromRows,Matrix.fromRows_mul,Matrix.mul_one,
      Matrix.one_mul,Matrix.mul_zero,Matrix.zero_mul,add_zero] using hM
  have h₁ := congrArg Matrix.toRows₁ hRead
  have h₂ := congrArg Matrix.toRows₂ hRead
  calc
    _ = Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ :=
      (Matrix.fromBlocks_toBlocks M).symm
    _ = _ := by
      rw [show M.toBlocks₁₁ = A' from h₁,show M.toBlocks₂₁ = 0 from h₂]

/-- The real determinant at any regular point of the affine flag chart. -/
theorem abs_det_fderiv_schurFlagAnchoredPivot_at
    (q : R → Fin k ↪ R) (U X : Matrix R R ℂ) (A : Matrix (Fin k) (Fin k) ℂ)
    (hA : A.IsUpperTriangular) (x : E) (hU : ‖U.det‖ = 1)
    (hx : ∀ r, (schurFlagRowPivotBlock q (U * schurFlagLocalFrame x) r).det ≠ 0) :
    let A' := A + schurFlagUpperDirection k m x
    let D := (schurFlagMovingAdaptedMatrix q U X A x).toBlocks₂₂
    |(fderiv ℝ (schurFlagAnchoredPivot q U X A) x).det| =
      (‖(Matrix.vandermonde fun i ↦ A' i i).det‖ ^ 2 *
        ∏ j : Fin k, ‖(D - A' j j • (1 : Matrix (Fin m) (Fin m) ℂ)).det‖ ^ 2) /
      (∏ r, ‖(schurFlagRowPivotBlock q (U * schurFlagLocalFrame x) r).det‖ ^ 2) := by
  intro A' D
  let U' := U * schurFlagChangeFrame x
  let X' := schurFlagPivotCompletedMatrix q U X A x
  let M := schurFlagMovingAdaptedMatrix q U X A x
  have hU' : ‖U'.det‖ = 1 := by simp [U',Matrix.det_mul,hU]
  have hunit : IsUnit U'.det :=
    isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mp (hU'.trans_ne one_ne_zero))
  have hUinv : ‖(U'⁻¹).det‖ = 1 := by
    rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv,norm_inv,hU',inv_one]
  have hMul : X' * U' = U' * Matrix.fromBlocks A' M.toBlocks₁₂ 0 D := by
    have h : X' * U' = U' * M := by
      change X' * U' = U' * (U'⁻¹ * X' * U')
      rw [← Matrix.mul_assoc U',← Matrix.mul_assoc U',Matrix.mul_nonsing_inv _ hunit,
        Matrix.one_mul]
    exact h.trans (congrArg (U' * ·)
      (schurFlagMovingAdaptedMatrix_eq_fromBlocks q U X A x hU hx))
  have hFrame : U' * schurFlagLocalFrame 0 = U * schurFlagLocalFrame x := by
    have h := schurFlagChangeFrame_mul_localFrame_recenter x 0
    simp only [map_zero,add_zero] at h
    change (U * schurFlagChangeFrame x) * schurFlagLocalFrame 0 = _
    rw [Matrix.mul_assoc,h]
  have hx' : ∀ r, (schurFlagRowPivotBlock q (U' * schurFlagLocalFrame 0) r).det ≠ 0 := by
    rwa [hFrame]
  calc
    _ = |(fderiv ℝ (schurFlagAnchoredPivot q U' X' A') 0).det| :=
      abs_det_fderiv_schurFlagAnchoredPivot_recenter q U X A x hx
    _ = _ := by
      rw [abs_det_fderiv_schurFlagAnchoredPivot q U' U'⁻¹ X' A' M.toBlocks₁₂ D
        (hA.add (schurFlagUpperDirection_isUpperTriangular x))
        (Matrix.nonsing_inv_mul _ hunit) hUinv hMul hx',hFrame]

private theorem charpoly_schurFlagMovingAdaptedMatrix
    (q : R → Fin k ↪ R) (U X : Matrix R R ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (x : E) (hU : ‖U.det‖ = 1)
    (hx : ∀ r, (schurFlagRowPivotBlock q (U * schurFlagLocalFrame x) r).det ≠ 0) :
    (schurFlagPivotCompletedMatrix q U X A x).charpoly =
      (A + schurFlagUpperDirection k m x).charpoly *
        ((schurFlagMovingAdaptedMatrix q U X A x).toBlocks₂₂).charpoly := by
  let U' := U * schurFlagChangeFrame x
  let X' := schurFlagPivotCompletedMatrix q U X A x
  let M := schurFlagMovingAdaptedMatrix q U X A x
  have hU' : ‖U'.det‖ = 1 := by simp [U',Matrix.det_mul,hU]
  have hunit : IsUnit U'.det :=
    isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mp (hU'.trans_ne one_ne_zero))
  have hM : M.charpoly = X'.charpoly := by
    change (U'⁻¹ * X' * U').charpoly = X'.charpoly
    rw [Matrix.charpoly_mul_comm,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hunit,Matrix.one_mul]
  have hh := congrArg Matrix.charpoly (schurFlagMovingAdaptedMatrix_eq_fromBlocks q U X A x hU hx)
  rw [Matrix.charpoly_fromBlocks_zero₂₁] at hh
  exact hM.symm.trans hh

/-- A simple completed matrix gives distinct flag eigenvalues, disjoint
from the spectrum of the complementary block. -/
theorem schurFlag_chart_simpleSpectrum
    (q : R → Fin k ↪ R) (U X : Matrix R R ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsUpperTriangular) (x : E) (hU : ‖U.det‖ = 1)
    (hx : ∀ r, (schurFlagRowPivotBlock q (U * schurFlagLocalFrame x) r).det ≠ 0)
    (hSimple : (schurFlagPivotCompletedMatrix q U X A x).charpoly.Separable) :
    let A' := A + schurFlagUpperDirection k m x
    let D := (schurFlagMovingAdaptedMatrix q U X A x).toBlocks₂₂
    Function.Injective (fun j ↦ A' j j) ∧
      ∀ j, (D - A' j j • (1 : Matrix (Fin m) (Fin m) ℂ)).det ≠ 0 := by
  intro A' D
  rw [charpoly_schurFlagMovingAdaptedMatrix q U X A x hU hx] at hSimple
  have hSimple' : (A'.charpoly * D.charpoly).Separable := hSimple
  have hA' : A'.IsUpperTriangular := hA.add (schurFlagUpperDirection_isUpperTriangular x)
  have hprod := Matrix.charpoly_of_isUpperTriangular A' hA'
  refine ⟨?_,?_⟩
  · have hSep := hSimple'.of_mul_left
    rw [hprod,Polynomial.separable_prod_X_sub_C_iff] at hSep
    exact hSep
  · intro j hz
    let z := A' j j
    have hp : A'.charpoly.eval z = 0 := by
      rw [hprod,Polynomial.eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [z]
    have hmat : Matrix.scalar (Fin m) z - D = -(D - z • (1 : Matrix (Fin m) (Fin m) ℂ)) := by
      ext a b
      by_cases h : a = b <;> simp [Matrix.scalar_apply,h]
    have hq : D.charpoly.eval z = 0 := by
      rw [Matrix.eval_charpoly,hmat,Matrix.det_neg,
        show (D-z • (1 : Matrix (Fin m) (Fin m) ℂ)).det = 0 from hz,mul_zero]
    obtain ⟨s,t,hcop⟩ := hSimple'.isCoprime
    have h := congrArg (fun p : Polynomial ℂ ↦ p.eval z) hcop
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,hp,hq,mul_zero,add_zero] at h
    exact zero_ne_one h

def schurFlagLocalJacobianWeight
    (q : R → Fin k ↪ R) (U X : Matrix R R ℂ) (A : Matrix (Fin k) (Fin k) ℂ) (x : E) : ℝ :=
  let B := A + schurFlagUpperDirection k m x
  let D := (schurFlagMovingAdaptedMatrix q U X A x).toBlocks₂₂
  (‖(Matrix.vandermonde fun i ↦ B i i).det‖ ^ 2 *
    ∏ j : Fin k, ‖(D - B j j • (1 : Matrix (Fin m) (Fin m) ℂ)).det‖ ^ 2) /
  (∏ r, ‖(schurFlagRowPivotBlock q (U * schurFlagLocalFrame x) r).det‖ ^ 2)

theorem schurFlagLocalJacobianWeight_ne_zero
    (q : R → Fin k ↪ R) (U X : Matrix R R ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsUpperTriangular) (x : E) (hU : ‖U.det‖ = 1)
    (hx : ∀ r, (schurFlagRowPivotBlock q (U * schurFlagLocalFrame x) r).det ≠ 0)
    (hSimple : (schurFlagPivotCompletedMatrix q U X A x).charpoly.Separable) :
    schurFlagLocalJacobianWeight q U X A x ≠ 0 := by
  obtain ⟨hSep,hComp⟩ := schurFlag_chart_simpleSpectrum q U X A hA x hU hx hSimple
  unfold schurFlagLocalJacobianWeight
  exact div_ne_zero
    (mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hSep)))
      (Finset.prod_ne_zero_iff.mpr (fun j _ ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr (hComp j)))))
    (Finset.prod_ne_zero_iff.mpr (fun r _ ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr (hx r))))

/-- The area formula on a measurable regular part of the Schur chart.
A fibre contributes its full sum of weights over the distinct preimages. -/
theorem schurFlagWeightedLocalCoarea
    (q : R → Fin k ↪ R) (U X : Matrix R R ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsUpperTriangular) (hU : ‖U.det‖ = 1)
    {s : Set E} (hs : MeasurableSet s)
    (hMinor : ∀ x ∈ s, ∀ r, (schurFlagRowPivotBlock q (U * schurFlagLocalFrame x) r).det ≠ 0)
    (hSep : ∀ x ∈ s, Function.Injective (fun j ↦ (A + schurFlagUpperDirection k m x) j j))
    (hComp : ∀ x ∈ s, ∀ j,
      ((schurFlagMovingAdaptedMatrix q U X A x).toBlocks₂₂ -
        (A + schurFlagUpperDirection k m x) j j • (1 : Matrix (Fin m) (Fin m) ℂ)).det ≠ 0)
    (g : E → ℝ≥0∞) (hg : Measurable g) :
    let p := schurFlagAnchoredPivot q U X A
    Measurable (fun w ↦ ∑' x : {x : E | x ∈ s ∧ p x = w}, g x) ∧
    (∫⁻ w, (∑' x : {x : E | x ∈ s ∧ p x = w}, g x)) =
      ∫⁻ x in s, ENNReal.ofReal
        (let A' := A + schurFlagUpperDirection k m x
         let D := (schurFlagMovingAdaptedMatrix q U X A x).toBlocks₂₂
         (‖(Matrix.vandermonde fun i ↦ A' i i).det‖ ^ 2 *
           ∏ j : Fin k, ‖(D - A' j j • (1 : Matrix (Fin m) (Fin m) ℂ)).det‖ ^ 2) /
         (∏ r, ‖(schurFlagRowPivotBlock q (U * schurFlagLocalFrame x) r).det‖ ^ 2)) * g x := by
  intro p
  have hd (x : E) (hx : x ∈ s) : HasStrictFDerivAt p (fderiv ℝ p x) x := by
    have h := (analyticAt_schurFlagAnchoredPivot q U X A x (hMinor x hx)).hasStrictFDerivAt.restrictScalars ℝ
    change HasStrictFDerivAt _ (fderiv ℝ _ x) x
    exact h.hasFDerivAt.fderiv ▸ h
  have hdet (x : E) (hx : x ∈ s) :=
    abs_det_fderiv_schurFlagAnchoredPivot_at q U X A hA x hU (hMinor x hx)
  have hReg (x : E) (hx : x ∈ s) : (fderiv ℝ p x).det ≠ 0 := by
    apply abs_ne_zero.mp
    rw [hdet x hx]
    exact div_ne_zero
      (mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr
        (Matrix.det_vandermonde_ne_zero_iff.mpr (hSep x hx))))
        (Finset.prod_ne_zero_iff.mpr (fun j _ ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr (hComp x hx j)))))
      (Finset.prod_ne_zero_iff.mpr (fun r _ ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr (hMinor x hx r))))
  obtain ⟨hm,he⟩ := regular_fiber_area volume hs hd hReg g hg
  refine ⟨hm,he.trans ?_⟩
  apply setLIntegral_congr_fun hs
  intro x hx
  change ENNReal.ofReal |(fderiv ℝ (schurFlagAnchoredPivot q U X A) x).det| * g x = _
  rw [hdet x hx]

end NHBandPoisson
