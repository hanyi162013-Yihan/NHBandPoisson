module

public import NHBandPoisson.SchurFlagHaarAverage
public import NHBandPoisson.UnitaryRowFrameExtension
public import NHBandPoisson.GinibreCayleyMeasurable
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable

/-! Polar normalization sends Gaussian columns to the Haar flag law.
The test function may distinguish bases within the flag. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Filter
open scoped MatrixOrder Matrix.Norms.L2Operator NNReal ENNReal ComplexOrder

namespace NHBandPoisson

variable {k m : ℕ}
local notation "F" => Fin k
local notation "R" => Fin k⊕Fin m
local notation "V" => Matrix R F ℂ
local notation "M" => Matrix F F ℂ

def schurFlagPolarColumns (X : V) : V := X*(CFC.sqrt (Xᴴ*X))⁻¹

theorem measurable_schurFlagPolarColumns : Measurable (schurFlagPolarColumns (k:=k) (m:=m)) := by
  have hG : Measurable (fun X : V ↦ Xᴴ*X) :=
    (continuous_id.matrix_conjTranspose.matrix_mul continuous_id).measurable
  have hI : Measurable (fun A : M ↦ A⁻¹) :=
    ginibreMeasurable_matrix_inv_of_continuous continuous_id
  have hS := hI.comp (CFC.measurable_sqrt.comp hG)
  apply Measurable.of_eval_matrix
  intro i j
  simp only [schurFlagPolarColumns,Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ fun b _ ↦
    (measurable_id.eval_matrix (i:=i) (j:=b)).mul (hS.eval_matrix (i:=b) (j:=j))

theorem schurFlagPolarColumns_gram (X : V) (hX : (Xᴴ*X).det≠0) :
    (schurFlagPolarColumns X)ᴴ*schurFlagPolarColumns X=1 := by
  let G := Xᴴ*X
  let S := CFC.sqrt G
  have hG : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self X
  have hSq : S*S=G := CFC.sqrt_mul_sqrt_self _ hG.nonneg
  have hU : IsUnit G.det := isUnit_iff_ne_zero.mpr hX
  rw [← hSq,Matrix.det_mul] at hU
  have hs : IsUnit S.det := isUnit_of_mul_isUnit_left hU
  have hA : (S⁻¹)ᴴ=S⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv]
    exact congrArg (fun T : M ↦ T⁻¹) (CFC.sqrt_nonneg G).isSelfAdjoint
  change (X*S⁻¹)ᴴ*(X*S⁻¹)=1
  rw [Matrix.conjTranspose_mul,hA,← Matrix.mul_assoc,Matrix.mul_assoc S⁻¹ Xᴴ X]
  change S⁻¹*G*S⁻¹=1
  rw [← hSq,← Matrix.mul_assoc S⁻¹ S S,Matrix.nonsing_inv_mul _ hs,Matrix.one_mul,
    Matrix.mul_nonsing_inv _ hs]

theorem schurFlagPolarColumns_mul_left (U : ComplexUnitary R) (X : V) :
    schurFlagPolarColumns (U.val*X)=U.val*schurFlagPolarColumns X := by
  have hG : (U.val*X)ᴴ*(U.val*X)=Xᴴ*X := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc Xᴴ,← Matrix.mul_assoc U.valᴴ,
      complexUnitary_conjTranspose_mul,Matrix.one_mul]
  simp only [schurFlagPolarColumns,hG,Matrix.mul_assoc]

theorem schurFlagPolarColumns_unitary (U : ComplexUnitary R) :
    schurFlagPolarColumns (schurFlagUnitaryColumns U)=schurFlagUnitaryColumns U := by
  have hI : (1:M)⁻¹=1 := Matrix.inv_eq_left_inv (by simp)
  rw [schurFlagPolarColumns,schurFlagUnitaryColumns_gram,CFC.sqrt_one,hI,Matrix.mul_one]

theorem exists_schurFlagUnitaryColumns_eq (Q : V) (hQ : Qᴴ*Q=1) :
    ∃ U : ComplexUnitary R,schurFlagUnitaryColumns U=Q := by
  let e : F↪R := ⟨Sum.inl,Sum.inl_injective⟩
  obtain ⟨U,hU⟩ := exists_unitaryRowFrame_eq e Qᴴ
    (by rw [Matrix.conjTranspose_conjTranspose,hQ])
  let u : ComplexUnitary R := ⟨U.valᴴ,Matrix.mem_unitaryGroup_iff.mpr
    (by
      change U.valᴴ*U.valᴴᴴ=1
      rw [Matrix.conjTranspose_conjTranspose,complexUnitary_conjTranspose_mul])⟩
  refine ⟨u,?_⟩
  ext i j
  have h := congrFun (congrFun hU j) i
  change U.val (.inl j) i=star (Q i j) at h
  change star (U.val (.inl j) i)=Q i j
  rw [h,star_star]

theorem ae_gaussianColumns_gram_det_ne_zero {σ : ℝ≥0} (hσ : σ≠0) :
    ∀ᵐ X : V ∂circularGaussianRowArrayLaw R F σ,(Xᴴ*X).det≠0 := by
  filter_upwards [ae_gaussianColumns_mem_schurFlagGaussianFrameRange (k:=k) (m:=m) hσ] with X hx
  obtain ⟨U,T,_,hT,hEq⟩ := exists_schurFlagGaussianColumns_unitary_mul X hx
  rw [← hEq,Matrix.conjTranspose_mul,Matrix.mul_assoc Tᴴ,
    ← Matrix.mul_assoc (schurFlagUnitaryColumns U)ᴴ,
    schurFlagUnitaryColumns_gram,Matrix.one_mul,Matrix.det_mul,Matrix.det_conjTranspose]
  exact mul_ne_zero (star_ne_zero.mpr hT) hT

theorem lintegral_gaussianColumns_polar_eq_haarFlag {σ : ℝ≥0} (hσ : σ≠0)
    (f : V→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ X,f (schurFlagPolarColumns X) ∂circularGaussianRowArrayLaw R F σ)=
      ∫⁻ u,f (schurFlagUnitaryColumns u) ∂complexUnitaryHaar R := by
  let f' (X : V) := f (schurFlagPolarColumns X)
  have hf' : Measurable f' := hf.comp measurable_schurFlagPolarColumns
  have h := lintegral_gaussianColumns_eq_haarFlag_of_orbits f' hf' (σ:=σ)
  rw [h]
  · simp only [f',schurFlagPolarColumns_unitary]
  filter_upwards [ae_gaussianColumns_gram_det_ne_zero (k:=k) (m:=m) hσ] with X hG
  obtain ⟨u,hu⟩ := exists_schurFlagUnitaryColumns_eq (schurFlagPolarColumns X)
    (schurFlagPolarColumns_gram X hG)
  refine ⟨u,fun g ↦ ?_⟩
  unfold f'
  rw [schurFlagPolarColumns_mul_left,← hu,schurFlagPolarColumns_unitary,schurFlagUnitaryColumns_mul]

end NHBandPoisson
