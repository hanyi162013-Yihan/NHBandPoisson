module

public import NHBandPoisson.ComplexKernelProjection
public import NHBandPoisson.GinibreCayleyMeasurable
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
public import Mathlib.Analysis.Matrix.Order

/-! An explicit measurable orthonormal complement for a complex
constraint with an invertible square pivot block. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k m : ℕ}
local notation "F" => Fin k
local notation "P" => Fin m
local notation "A" => Matrix F F ℂ
local notation "B" => Matrix F P ℂ

/-- Normalize the graph used to solve the constraint on its pivot block. -/
def ginibrePivotComplement (H : A) (K : B) : Matrix (F⊕P) P ℂ :=
  let T := constraintKernelGraph (H⁻¹*K)
  T*(CFC.sqrt (Tᴴ*T))⁻¹

theorem ginibrePivotComplement_isometry (H : A) (K : B) :
    (ginibrePivotComplement H K)ᴴ*ginibrePivotComplement H K=1 := by
  let V := constraintKernelGraph (H⁻¹*K)
  let G := Vᴴ*V
  let S := CFC.sqrt G
  have hG : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self V
  have hS : S*S=G := CFC.sqrt_mul_sqrt_self _ hG.nonneg
  have hDet : IsUnit G.det := isUnit_iff_ne_zero.mpr (det_constraintKernelGraph_gram_ne_zero _)
  rw [← hS,Matrix.det_mul] at hDet
  have hSDet : IsUnit S.det := isUnit_of_mul_isUnit_left hDet
  have hSAdj : (S⁻¹)ᴴ=S⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv]
    exact congrArg (fun T : Matrix P P ℂ ↦ T⁻¹) (CFC.sqrt_nonneg G).isSelfAdjoint
  change (V*S⁻¹)ᴴ*(V*S⁻¹)=1
  rw [Matrix.conjTranspose_mul,hSAdj,← Matrix.mul_assoc,Matrix.mul_assoc S⁻¹ Vᴴ V]
  change S⁻¹*G*S⁻¹=1
  rw [← hS,← Matrix.mul_assoc S⁻¹ S S,Matrix.nonsing_inv_mul _ hSDet,
    Matrix.one_mul,Matrix.mul_nonsing_inv _ hSDet]

theorem constraintPivotMatrix_mul_ginibrePivotComplement_eq_zero
    (H : A) (K : B) (hH : IsUnit H.det) :
    constraintPivotMatrix H K*ginibrePivotComplement H K=0 := by
  let D := H⁻¹*K
  let T := constraintKernelGraph D
  have hD : H*D=K := Matrix.mul_nonsing_inv_cancel_left H K hH
  have hZ : constraintPivotMatrix H K*T=0 := by
    rw [← hD]
    exact constraintKernelGraph_mul_eq_zero H D
  change constraintPivotMatrix H K*(T*(CFC.sqrt (Tᴴ*T))⁻¹)=0
  rw [← Matrix.mul_assoc,hZ,Matrix.zero_mul]

theorem measurable_ginibrePivotComplement {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω→A} {K : Ω→B} (hH : Measurable H) (hK : Measurable K) :
    Measurable (fun x ↦ ginibrePivotComplement (H x) (K x)) := by
  let D (x : Ω) := (H x)⁻¹*K x
  have hInv : Measurable (fun x ↦ (H x)⁻¹) :=
    (ginibreMeasurable_matrix_inv_of_continuous (continuous_id : Continuous (id : A→A))).comp hH
  have hD : Measurable D := by
    apply Measurable.of_eval_matrix
    intro i j
    simp only [D,Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun b _ ↦
      (hInv.eval_matrix (i:=i) (j:=b)).mul (hK.eval_matrix (i:=b) (j:=j))
  let T (x : Ω) := constraintKernelGraph (D x)
  have hT : Measurable T := by
    apply Measurable.of_eval_matrix
    intro i j
    cases i
    · exact hD.eval_matrix.neg
    · exact measurable_const
  have ht : Measurable (fun x ↦ (T x)ᴴ) := by
    apply Measurable.of_eval_matrix
    intro i j
    exact Complex.continuous_conj.measurable.comp (hT.eval_matrix (i:=j) (j:=i))
  have hG : Measurable (fun x ↦ (T x)ᴴ*T x) := by
    apply Measurable.of_eval_matrix
    intro i j
    simp only [Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun b _ ↦
      (ht.eval_matrix (i:=i) (j:=b)).mul (hT.eval_matrix (i:=b) (j:=j))
  have hR := (ginibreMeasurable_matrix_inv_of_continuous
    (continuous_id : Continuous (id : Matrix P P ℂ→Matrix P P ℂ))).comp
    (CFC.measurable_sqrt.comp hG)
  apply Measurable.of_eval_matrix
  intro i j
  simp only [ginibrePivotComplement,Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ fun b _ ↦
    (hT.eval_matrix (i:=i) (j:=b)).mul (hR.eval_matrix (i:=b) (j:=j))

section Frame

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Reindex the measurable complement to the rows of the original frame. -/
def ginibreFrameComplement (e : I≃F⊕P) (Q : Matrix I F ℂ) : Matrix I P ℂ :=
  (ginibrePivotComplement (Qᴴ.submatrix id (e.symm ∘ Sum.inl))
    (Qᴴ.submatrix id (e.symm ∘ Sum.inr))).submatrix e id

omit [DecidableEq I] in
theorem ginibreFrameComplement_isometry (e : I≃F⊕P) (Q : Matrix I F ℂ) :
    (ginibreFrameComplement e Q)ᴴ*ginibreFrameComplement e Q=1 := by
  unfold ginibreFrameComplement
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    ginibrePivotComplement_isometry]
  rfl

theorem ginibreFrameComplement_orthogonal (e : I≃F⊕P) (Q : Matrix I F ℂ)
    (hQ : IsUnit (Qᴴ.submatrix id (e.symm ∘ Sum.inl)).det) :
    Qᴴ*ginibreFrameComplement e Q=0 := by
  let H := Qᴴ.submatrix id (e.symm ∘ Sum.inl)
  let K := Qᴴ.submatrix id (e.symm ∘ Sum.inr)
  let V := ginibrePivotComplement H K
  have hRow : Qᴴ.submatrix id e.symm=constraintPivotMatrix H K := by
    ext i (j|j) <;> rfl
  calc
    _ = (Qᴴ.submatrix id e.symm)*V := by
      have hV : (ginibreFrameComplement e Q).submatrix e.symm id=V := by
        ext i j
        change V (e (e.symm i)) j=V i j
        rw [Equiv.apply_symm_apply]
      rw [← hV,Matrix.submatrix_mul_equiv]
      rfl
    _ = _ := by rw [hRow,constraintPivotMatrix_mul_ginibrePivotComplement_eq_zero H K hQ]

theorem ginibreFrameComplement_frameGram (e : I≃F⊕P) (Q : Matrix I F ℂ)
    (hGram : Qᴴ*Q=1) (hQ : IsUnit (Qᴴ.submatrix id (e.symm ∘ Sum.inl)).det) :
    (Matrix.fromCols Q (ginibreFrameComplement e Q))ᴴ*
      Matrix.fromCols Q (ginibreFrameComplement e Q)=1 := by
  have hQV := ginibreFrameComplement_orthogonal e Q hQ
  have hVQ : (ginibreFrameComplement e Q)ᴴ*Q=0 := by
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose hQV
  rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.fromRows_mul_fromCols,
    hGram,hQV,hVQ,ginibreFrameComplement_isometry,Matrix.fromBlocks_one]

omit [Fintype I] [DecidableEq I] in
theorem measurable_ginibreFrameComplement {Ω : Type*} [MeasurableSpace Ω]
    (e : I≃F⊕P) {Q : Ω→Matrix I F ℂ} (hQ : Measurable Q) :
    Measurable (fun x ↦ ginibreFrameComplement e (Q x)) := by
  have hH : Measurable (fun x ↦ (Q x)ᴴ.submatrix id (e.symm ∘ Sum.inl)) := by
    apply Measurable.of_eval_matrix
    intro i j
    exact Complex.continuous_conj.measurable.comp (hQ.eval_matrix (i:=e.symm (.inl j)) (j:=i))
  have hK : Measurable (fun x ↦ (Q x)ᴴ.submatrix id (e.symm ∘ Sum.inr)) := by
    apply Measurable.of_eval_matrix
    intro i j
    exact Complex.continuous_conj.measurable.comp (hQ.eval_matrix (i:=e.symm (.inr j)) (j:=i))
  apply Measurable.of_eval_matrix
  intro i j
  exact (measurable_ginibrePivotComplement hH hK).eval_matrix (i:=e i) (j:=j)

end Frame

end NHBandPoisson
