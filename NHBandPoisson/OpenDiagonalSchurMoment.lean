module

public import NHBandPoisson.GaussianDiagonalNonsingular
public import NHBandPoisson.GaussianJoiningBondMoment
public import NHBandPoisson.TriangularProductMoment

/-! Gaussian averaging of the successive diagonal inverses in the
effective open chain. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

variable {w W n : ℕ}

theorem measurable_matrixMul_complex {X I J K : Type*} [MeasurableSpace X] [Fintype J]
    {A : X → Matrix I J ℂ} {B : X → Matrix J K ℂ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun x ↦ A x*B x) := by
  apply Measurable.of_eval_matrix
  intro i k
  simp only [Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ fun j _ ↦
    (hA.eval_matrix (i := i) (j := j)).mul (hB.eval_matrix (i := j) (j := k))

theorem measurable_openLeadingSchur (W n : ℕ) :
    Measurable (openLeadingSchur (W := W) (n := n)) := by
  let u (r : Fin W) : Site W (n+1) := (0,r)
  let v := openTailSite (W := W) (n := n)
  have hA : Measurable (fun A : BandMatrix W (n+1) ↦ A.submatrix u u) :=
    (continuous_id.matrix_submatrix u u).measurable
  have hB : Measurable (fun A : BandMatrix W (n+1) ↦ A.submatrix u v) :=
    (continuous_id.matrix_submatrix u v).measurable
  have hD : Measurable (fun A : BandMatrix W (n+1) ↦ (A.submatrix v v)⁻¹) :=
    measurable_complexMatrixInverse.comp (continuous_id.matrix_submatrix v v).measurable
  have hC : Measurable (fun A : BandMatrix W (n+1) ↦ A.submatrix v u) :=
    (continuous_id.matrix_submatrix v u).measurable
  have hP := measurable_matrixMul_complex (measurable_matrixMul_complex hB hD) hC
  apply measurable_complexMatrixInverse.comp
  apply Measurable.of_eval_matrix
  intro i j
  exact (hA.eval_matrix (i := i) (j := j)).sub (hP.eval_matrix (i := i) (j := j))

theorem measurable_openSuccessiveSchur (W n : ℕ) (i : Fin (n+1)) :
    Measurable (openSuccessiveSchur W n i) := by
  induction n with
  | zero => exact measurable_openLeadingSchur W 0
  | succ n ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [show openSuccessiveSchur W (n+1) 0 = openLeadingSchur from
        funext (fun A ↦ openSuccessiveSchur_zero A)]
      exact measurable_openLeadingSchur W (n+1)
    · rw [show openSuccessiveSchur W (n+1) j.succ =
        openSuccessiveSchur W n j ∘ openTailMatrix from funext fun A ↦ openSuccessiveSchur_succ A j]
      exact (ih j).comp (continuous_id.matrix_submatrix openTailSite openTailSite).measurable

theorem ofReal_finset_prod_rpow {I : Type*} (s : Finset I) (f : I → ℝ) (p : ℝ)
    (hf : ∀ i∈s, 0≤f i) :
    ENNReal.ofReal ((∏ i ∈ s, f i)^p)=∏ i ∈ s, ENNReal.ofReal ((f i)^p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs : ∀ j∈s, 0≤f j := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have h0 : 0≤f i := hf i (Finset.mem_insert_self ..)
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Real.mul_rpow h0 (Finset.prod_nonneg hs),
      ENNReal.ofReal_mul (Real.rpow_nonneg h0 _),ih hs]

noncomputable def gaussianDiagonalInverseBound (w W : ℕ) (p : ℝ) : ℝ≥0∞ :=
  (W : ℝ≥0∞)*ENNReal.ofReal ((1+(1-p)⁻¹)*(3*(w : ℝ))^p)

/-- Integrating the independent diagonal additions costs one uniform
dense-block bound per retained block. The directed off-diagonal
factors are held fixed. -/
theorem lintegral_openDiagonalSchurMoment_le_of_bound (hw : 0<w) (A : BandMatrix W (n+1))
    (hA : openPathSupportedMatrix A) {p : ℝ} (hp : 0<p) (K : ℝ≥0∞)
    (hDense : ∀ M : Matrix (Fin W) (Fin W) ℂ,
      (∫⁻ Y, ENNReal.ofReal ((matrixSquareMass (M+extractBlock Y 0 0)⁻¹)^p) ∂denseBoxLaw w W 1)≤K) :
    (∫⁻ Y, ENNReal.ofReal ((matrixSquareMass
      (extractBlock (openAddDiagonal A Y)⁻¹ 0 (Fin.last n)))^p)
        ∂Measure.pi (fun _ : Fin (n+1) ↦ denseBoxLaw w W 1)) ≤
      K^(n+1)*
        ∏ e : Fin n, ENNReal.ofReal ((matrixSquareMass (openForwardBlock A e))^p) := by
  let μ := denseBoxLaw w W 1
  let ν := Measure.pi (fun _ : Fin (n+1) ↦ μ)
  let B := K
  let C := ∏ e : Fin n, ENNReal.ofReal ((matrixSquareMass (openForwardBlock A e))^p)
  let f (i : Fin (n+1)) (Y : Fin (n+1) → BandMatrix W 1) :=
    ENNReal.ofReal ((matrixSquareMass (openSuccessiveSchur W n i (openAddDiagonal A Y)))^p)
  have hf (i : Fin (n+1)) : Measurable (f i) := by
    change Measurable ((fun T : Matrix (Fin W) (Fin W) ℂ ↦
      ENNReal.ofReal ((matrixSquareMass T)^p)) ∘ (openSuccessiveSchur W n i ∘ openAddDiagonal A))
    exact (ENNReal.measurable_ofReal.comp ((measurable_realRpow_const p).comp measurable_matrixSquareMass)).comp
      ((measurable_openSuccessiveSchur W n i).comp (measurable_openAddDiagonal A))
  have hs (i : Fin (n+1)) (x y : Fin (n+1) → BandMatrix W 1)
      (he : ∀ j, i≤j → x j=y j) : f i x=f i y := by
    simp only [f,openSuccessiveSchur_addDiagonal_eq_of_tail_eq A i x y he]
  have hb (i : Fin (n+1)) (x : Fin (n+1) → BandMatrix W 1) :
      (∫⁻ X, f i (Function.update x i X) ∂μ)≤B := by
    obtain ⟨M,hM⟩ := openSuccessiveSchur_update_addDiagonal A i x
    have h (X : BandMatrix W 1) : f i (Function.update x i X)=
        ENNReal.ofReal ((matrixSquareMass (M+extractBlock X 0 0)⁻¹)^p) :=
      congrArg (fun T ↦ ENNReal.ofReal ((matrixSquareMass T)^p)) (hM X)
    simp_rw [h]
    exact hDense M
  have hI := lintegral_triangularProduct_le μ B (n+1) f hf hs hb
  calc
    _ ≤ ∫⁻ Y, (∏ i : Fin (n+1), f i Y)*C ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_openAddDiagonal_tailDetNonzero hw A] with Y hY
      change openTailDetNonzero W n (openAddDiagonal A Y) at hY
      have hD := matrixSquareMass_openCorner_le_schurProduct _ (openPathSupportedMatrix_addDiagonal hA Y) hY
      have hP := ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (matrixSquareMass_nonneg _) hD hp.le)
      have hF (e : Fin n) :
          matrixSquareMass (openForwardBlock (openAddDiagonal A Y) e) =
            matrixSquareMass (openForwardBlock A e) := congrArg matrixSquareMass (openForwardBlock_addDiagonal A Y e)
      simp_rw [hF] at hP
      have hNN : 0≤∏ i : Fin (n+1), matrixSquareMass (openSuccessiveSchur W n i (openAddDiagonal A Y)) :=
        Finset.prod_nonneg fun _ _ ↦ matrixSquareMass_nonneg _
      rw [Real.mul_rpow hNN (Finset.prod_nonneg fun _ _ ↦ matrixSquareMass_nonneg _),
        ENNReal.ofReal_mul (Real.rpow_nonneg hNN p),
        ofReal_finset_prod_rpow Finset.univ _ _ (fun _ _ ↦ matrixSquareMass_nonneg _),
        ofReal_finset_prod_rpow Finset.univ _ _ (fun _ _ ↦ matrixSquareMass_nonneg _)] at hP
      exact hP
    _ = (∫⁻ Y, ∏ i : Fin (n+1), f i Y ∂ν)*C :=
      lintegral_mul_const _ (Finset.measurable_fun_prod _ fun i _ ↦ hf i)
    _ ≤ _ := mul_le_mul_of_nonneg_right hI zero_le

theorem lintegral_openDiagonalSchurMoment_le (hw : 0<w) (A : BandMatrix W (n+1))
    (hA : openPathSupportedMatrix A) {p : ℝ} (hp : 0<p) (hp' : p<1) :
    (∫⁻ Y, ENNReal.ofReal ((matrixSquareMass
      (extractBlock (openAddDiagonal A Y)⁻¹ 0 (Fin.last n)))^p)
        ∂Measure.pi (fun _ : Fin (n+1) ↦ denseBoxLaw w W 1)) ≤
      (gaussianDiagonalInverseBound w W p)^(n+1)*
        ∏ e : Fin n, ENNReal.ofReal ((matrixSquareMass (openForwardBlock A e))^p) :=
  lintegral_openDiagonalSchurMoment_le_of_bound hw A hA hp _
    (fun M ↦ lintegral_denseDiagonalInverseBlock_le hw M hp hp')

end NHBandPoisson
