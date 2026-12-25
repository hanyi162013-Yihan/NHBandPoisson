module

public import NHBandPoisson.BoxDiagonalSchurMoment

/-! A scalar diagonal Schur factor and its dependence on the exterior
of the selected scalar entry. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal

namespace NHBandPoisson

variable {J : Type*} [Fintype J] [DecidableEq J]

def scalarSiteSplit (i : J) : Unit ⊕ {j : J // j≠i} ≃ J where
  toFun := Sum.elim (fun _ ↦ i) Subtype.val
  invFun j := if h : j=i then Sum.inl () else Sum.inr ⟨j,h⟩
  left_inv x := by
    rcases x with ⟨⟩ | j
    · change (if h : i=i then (Sum.inl () : Unit ⊕ {j : J // j≠i}) else Sum.inr ⟨i,h⟩)=_
      rw [dite_eq_left rfl]
    · change (if h : j.val=i then (Sum.inl () : Unit ⊕ {j : J // j≠i}) else Sum.inr ⟨j.val,h⟩)=_
      rw [dite_eq_right j.property]
  right_inv j := by
    change Sum.elim (fun _ : Unit ↦ i) (Subtype.val : {j : J // j≠i} → J)
      (if h : j=i then Sum.inl () else Sum.inr ⟨j,h⟩)=j
    by_cases h : j=i
    · rw [dite_eq_left h]
      exact h.symm
    · rw [dite_eq_right h]
      rfl

def scalarPrincipalMinor (M : Matrix J J ℂ) (i : J) : Matrix {j : J // j≠i} {j : J // j≠i} ℂ :=
  M.submatrix Subtype.val Subtype.val

def scalarSchurRow (M : Matrix J J ℂ) (i : J) : Matrix Unit {j : J // j≠i} ℂ :=
  M.submatrix (fun _ ↦ i) Subtype.val

def scalarSchurCol (M : Matrix J J ℂ) (i : J) : Matrix {j : J // j≠i} Unit ℂ :=
  M.submatrix Subtype.val (fun _ ↦ i)

noncomputable def scalarSchurShift (M : Matrix J J ℂ) (i : J) : ℂ :=
  -(scalarSchurRow M i*(scalarPrincipalMinor M i)⁻¹*scalarSchurCol M i) () ()

theorem inv_diagonal_eq_scalarSchur (M : Matrix J J ℂ) (i : J)
    (hM : M.det≠0) (hD : (scalarPrincipalMinor M i).det≠0) :
    M⁻¹ i i=(M i i+scalarSchurShift M i)⁻¹ := by
  let E := scalarSiteSplit i
  have h := submatrix_inv_eq_schur M E hM hD
  have hv := congrArg (fun T : Matrix Unit Unit ℂ ↦ T () ()) h
  change M⁻¹ i i=(((M.submatrix (fun _ : Unit ↦ i) (fun _ : Unit ↦ i))-
      scalarSchurRow M i*(scalarPrincipalMinor M i)⁻¹*scalarSchurCol M i)⁻¹) () () at hv
  let U : Matrix Unit Unit ℂ := M.submatrix (fun _ : Unit ↦ i) (fun _ : Unit ↦ i)-
    scalarSchurRow M i*(scalarPrincipalMinor M i)⁻¹*scalarSchurCol M i
  change M⁻¹ i i=U⁻¹ () () at hv
  rw [Matrix.inv_subsingleton U] at hv
  unfold U at hv
  simpa [Matrix.diagonal_apply_eq,Ring.inverse_eq_inv,scalarSchurShift,sub_eq_add_neg] using hv

theorem measurable_scalarSchurShift (i : J) : Measurable (fun M : Matrix J J ℂ ↦ scalarSchurShift M i) := by
  have hB : Measurable (fun M : Matrix J J ℂ ↦ scalarSchurRow M i) :=
    (continuous_id.matrix_submatrix _ _).measurable
  have hC : Measurable (fun M : Matrix J J ℂ ↦ scalarSchurCol M i) :=
    (continuous_id.matrix_submatrix _ _).measurable
  have hD : Measurable (fun M : Matrix J J ℂ ↦ (scalarPrincipalMinor M i)⁻¹) :=
    measurable_complexMatrixInverse.comp (continuous_id.matrix_submatrix _ _).measurable
  exact ((measurable_matrixMul_complex (measurable_matrixMul_complex hB hD) hC).eval_matrix
    (i := ()) (j := ())).neg

theorem scalarSchurShift_eq_of_exterior {M N : Matrix J J ℂ} (i : J)
    (h : ∀ j k, j≠i ∨ k≠i → M j k=N j k) : scalarSchurShift M i=scalarSchurShift N i := by
  have hB : scalarSchurRow M i=scalarSchurRow N i := by
    ext j k
    exact h i k.val (Or.inr k.property)
  have hC : scalarSchurCol M i=scalarSchurCol N i := by
    ext j k
    exact h j.val i (Or.inl j.property)
  have hD : scalarPrincipalMinor M i=scalarPrincipalMinor N i := by
    ext j k
    exact h j.val k.val (Or.inl j.property)
  rw [scalarSchurShift,scalarSchurShift,hB,hC,hD]

noncomputable def scalarGaussianInverseBound (W : ℕ) (p : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1+(1-p)⁻¹)*(2*(((6*(W : ℝ≥0))⁻¹ : ℝ≥0) : ℝ))^(-p))

theorem lintegral_entryLaw_shiftedInverse_le {W : ℕ} (hW : 0<W) (z : ℂ) {p : ℝ} (hp : 0<p) (hp' : p<1) :
    (∫⁻ x, ENNReal.ofReal ((‖(x+z)⁻¹‖^2)^p) ∂entryLaw W) ≤ scalarGaussianInverseBound W p := by
  rw [entryLaw_eq_circularGaussian]
  have hs : (0 : ℝ≥0)<(6*(W : ℝ≥0))⁻¹ := by positivity
  have h (x : ℂ) : ENNReal.ofReal ((‖(x+z)⁻¹‖^2)^p)=ENNReal.ofReal ((‖x-(-z)‖^2)^(-p)) := by
    rw [norm_inv,inv_pow,← Real.rpow_neg_eq_inv_rpow,sub_neg_eq_add]
  simp_rw [h]
  exact lintegral_circularGaussian_inverseSquaredPower_le hs (-z) hp hp'

end NHBandPoisson
