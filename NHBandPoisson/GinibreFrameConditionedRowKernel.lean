module

public import NHBandPoisson.GinibreFrameRankQuadraticIntegral
public import NHBandPoisson.GinibreFrameClosingMeasurable
public import Mathlib.Probability.Kernel.Basic

/-! Freezing the preceding triangular ranks and the diagonal gives
a measurable probability kernel for the next shear row. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder

namespace NHBandPoisson

variable {n k : ℕ}
local notation "I" => Fin k
local notation "J" => Fin (n+1)
local notation "F" => Fin n × I
local notation "X" => HermitianMatrixCoordinates k
local notation "D" => (Fin n → ℝ) × (Fin n → X)
local notation "M" => Matrix I I ℂ
local notation "V" => Fin n → I → ℂ
local notation "Y" => EuclideanSpace ℝ (F × Fin 2)

private theorem measurable_rectangular_mul {U A B C : Type*} [MeasurableSpace U]
    [Fintype A] [Fintype B] [Fintype C]
    {f : U → Matrix A B ℂ} {g : U → Matrix B C ℂ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun p ↦ f p*g p) := by
  apply Measurable.of_eval_matrix
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ fun b _ ↦ (hf.eval_matrix (i:=i) (j:=b)).mul
    (hg.eval_matrix (i:=b) (j:=j))

private theorem measurable_matrix_adjoint {U A B : Type*} [MeasurableSpace U] [Fintype A] [Fintype B]
    {f : U → Matrix A B ℂ} (hf : Measurable f) : Measurable (fun p ↦ (f p)ᴴ) :=
  continuous_id.matrix_conjTranspose.measurable.comp hf

theorem measurable_ginibreFrameClosingGaussianConstraint :
    Measurable (fun p : D ↦ ginibreFrameClosingGaussianConstraint p.1 p.2) := by
  let e := ginibreFrameGaussianRowIndex n k
  apply Measurable.of_eval_matrix
  intro i j
  change Measurable (fun p : D ↦ star (ginibreFrameClosingRowWeight p.1 p.2 (e j).1 (e j).2 i))
  exact continuous_star.measurable.comp (measurable_ginibreFrameClosingRowWeight (e j).1).eval_matrix

theorem measurable_ginibreFrameConstraintDensityRatio (K : Matrix J J ℂ) :
    Measurable (fun p : D ↦ ginibreRowConstraintDensityRatio K
      (ginibreFrameClosingRowWeight p.1 p.2)) := by
  let S := ginibreFrameReindexedRowCovariance (k:=k) K
  let A (p : D) := ginibreFrameClosingGaussianConstraint p.1 p.2
  have hA : Measurable A := measurable_ginibreFrameClosingGaussianConstraint
  have hQ : Measurable (fun p ↦ gaussianConstraintCovariance S (A p)) :=
    measurable_rectangular_mul (measurable_rectangular_mul hA measurable_const)
      (measurable_matrix_adjoint hA)
  unfold ginibreRowConstraintDensityRatio
  simp_rw [← gaussianConstraintCovariance_ginibreFrameReindexedRowCovariance]
  exact measurable_const.div (Complex.continuous_re.measurable.comp
    (continuous_id.matrix_det.measurable.comp hQ))

theorem measurable_ginibreFrameClosingGaussianResidual (K : Matrix J J ℂ) :
    Measurable (fun p : D ↦ gaussianConstraintResidual (ginibreFrameReindexedRowCovariance (k := k) K)
      (ginibreFrameClosingGaussianConstraint p.1 p.2)) := by
  let S := ginibreFrameReindexedRowCovariance (k:=k) K
  let A (p : D) := ginibreFrameClosingGaussianConstraint p.1 p.2
  let Q (p : D) := gaussianConstraintCovariance S (A p)
  let E (p : D) := gaussianConstraintRegression S (A p)
  have hA : Measurable A := measurable_ginibreFrameClosingGaussianConstraint
  have hQ : Measurable Q :=
    measurable_rectangular_mul (measurable_rectangular_mul hA measurable_const)
      (measurable_matrix_adjoint hA)
  have hInv : Measurable (fun p ↦ (Q p)⁻¹) :=
    (ginibreMeasurable_matrix_inv_of_continuous (k:=k) continuous_id).comp hQ
  have hE : Measurable E :=
    measurable_rectangular_mul (measurable_rectangular_mul measurable_const (measurable_matrix_adjoint hA))
      hInv
  have hEA : Measurable (fun p ↦ E p*A p) := measurable_rectangular_mul hE hA
  apply Measurable.of_eval_matrix
  intro i j
  exact measurable_const.sub hEA.eval_matrix

theorem measurable_ginibreFrameConditionalRowCovariance (K : Matrix J J ℂ) :
    Measurable (fun p : D ↦ ginibreFrameConditionalRowCovariance K p.1 p.2) := by
  let S := ginibreFrameReindexedRowCovariance (k := k) K
  let A (p : D) := ginibreFrameClosingGaussianConstraint p.1 p.2
  let P (p : D) := gaussianConstraintResidual S (A p)
  let B : Matrix F (F ⊕ I) ℂ := gaussianConstraintFreeReadout
  have hP : Measurable P := measurable_ginibreFrameClosingGaussianResidual K
  change Measurable (fun p ↦ B*(P p*S*(P p)ᴴ)*Bᴴ)
  exact measurable_rectangular_mul
    (measurable_rectangular_mul measurable_const
      (measurable_rectangular_mul (measurable_rectangular_mul hP measurable_const)
        (measurable_matrix_adjoint hP))) measurable_const

def ginibreFrameCoupledFreeRow (K : Matrix J J ℂ)
    (p : D × EuclideanSpace ℝ ((F ⊕ I) × Fin 2)) : V :=
  let S := ginibreFrameReindexedRowCovariance (k := k) K
  let A := ginibreFrameClosingGaussianConstraint p.1.1 p.1.2
  let B : Matrix F (F ⊕ I) ℂ := gaussianConstraintFreeReadout
  let P := gaussianConstraintResidual S A
  (ginibreComplexRowRealificationEquiv n k).symm
    (gaussianMatrixReadout (gaussianComplexMatrixRealification (B * P)) p.2)

set_option maxHeartbeats 4000000 in
theorem measurable_ginibreFrameCoupledFreeRow (K : Matrix J J ℂ) :
    Measurable (ginibreFrameCoupledFreeRow (k := k) K) := by
  let S := ginibreFrameReindexedRowCovariance (k := k) K
  let A (p : D) := ginibreFrameClosingGaussianConstraint p.1 p.2
  let B : Matrix F (F ⊕ I) ℂ := gaussianConstraintFreeReadout
  let P (p : D) := gaussianConstraintResidual S (A p)
  let T (p : D) := gaussianComplexMatrixRealification (B * P p)
  have hMat : Measurable (fun p : D ↦ B * P p) :=
    measurable_rectangular_mul measurable_const (measurable_ginibreFrameClosingGaussianResidual K)
  have hM : Measurable T := by
    apply Measurable.of_eval_matrix
    intro i j
    simp only [T, gaussianComplexMatrixRealification]
    have hv := hMat.eval_matrix (i := i.1) (j := j.1)
    split_ifs
    · exact Complex.continuous_re.measurable.comp hv
    · exact (Complex.continuous_im.measurable.comp hv).neg
    · exact Complex.continuous_im.measurable.comp hv
  have hRead : Measurable (fun p : D × EuclideanSpace ℝ ((F ⊕ I) × Fin 2) ↦
      T p.1 *ᵥ p.2.ofLp) := by
    apply Measurable.of_eval
    intro i
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_fun_sum _ fun j _ ↦
      ((hM.eval_matrix (i := i) (j := j)).comp measurable_fst).mul
        (((PiLp.proj 2 (fun _ : (F ⊕ I) × Fin 2 ↦ ℝ) j :
          EuclideanSpace ℝ ((F ⊕ I) × Fin 2) →L[ℝ] ℝ).continuous.measurable).comp measurable_snd)
  have hmv : Measurable (fun p : D × EuclideanSpace ℝ ((F ⊕ I) × Fin 2) ↦
      gaussianMatrixReadout (T p.1) p.2) :=
    (PiLp.continuous_toLp 2 (fun _ : F × Fin 2 ↦ ℝ)).measurable.comp hRead
  change Measurable (fun p : D × EuclideanSpace ℝ ((F ⊕ I) × Fin 2) ↦
    (ginibreComplexRowRealificationEquiv n k).symm (gaussianMatrixReadout (T p.1) p.2))
  exact (ginibreComplexRowRealificationEquiv n k).symm.measurable.comp hmv

private def ginibreFrameConditionalRowRealCovariance (K : Matrix J J ℂ) (hK : K.PosDef)
    (p : D) : GaussianCovarianceCone (F × Fin 2) :=
  ⟨gaussianProperComplexRealCovariance (ginibreFrameConditionalRowCovariance K p.1 p.2),
    posSemidef_gaussianProperComplexRealCovariance
      (ginibreFrameConditionalRowCovariance_posDef K hK p.1 p.2).posSemidef⟩

private theorem measurable_ginibreFrameConditionalRowRealCovariance
    (K : Matrix J J ℂ) (hK : K.PosDef) :
    Measurable (ginibreFrameConditionalRowRealCovariance (k:=k) K hK) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval_matrix
  intro i j
  have h := (measurable_ginibreFrameConditionalRowCovariance (k:=k) K).eval_matrix (i:=i.1) (j:=j.1)
  simp only [gaussianProperComplexRealCovariance,
    Matrix.smul_apply,smul_eq_mul,gaussianComplexMatrixRealification]
  split_ifs <;> fun_prop

def ginibreFrameConditionedRowKernel (K : Matrix J J ℂ) (hK : K.PosDef) :
    Kernel D V where
  toFun p := (gaussianProperComplex (ginibreFrameConditionalRowCovariance K p.1 p.2)).map
    (ginibreComplexRowRealificationEquiv n k).symm
  measurable' := by
    let R := ginibreComplexRowRealificationEquiv n k
    let C := ginibreFrameConditionalRowRealCovariance (k:=k) K hK
    let T (p : D × Y) := R.symm (sampleGaussianAtCovariance (C p.1,p.2))
    have hm : Measurable T := R.symm.measurable.comp
      (continuous_sampleGaussianAtCovariance.measurable.comp
        (((measurable_ginibreFrameConditionalRowRealCovariance (k:=k) K hK).comp measurable_fst).prodMk
          measurable_snd))
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have he (p : D) :
        ((gaussianProperComplex (ginibreFrameConditionalRowCovariance K p.1 p.2)).map R.symm) s =
          (stdGaussian Y) (Prod.mk p ⁻¹' (T ⁻¹' s)) := by
      change (((multivariateGaussian (0:Y) (C p).val)).map R.symm) s=_
      have hm' : Measurable (fun x : Y ↦ sampleGaussianAtCovariance (C p,x)) :=
        continuous_sampleGaussianAtCovariance.measurable.comp (measurable_const.prodMk measurable_id)
      rw [← map_stdGaussian_sampleGaussianAtCovariance (C p),Measure.map_map R.symm.measurable hm']
      have hT : Measurable (R.symm ∘ fun x : Y ↦ sampleGaussianAtCovariance (C p,x)) :=
        R.symm.measurable.comp hm'
      rw [Measure.map_apply hT hs]
      rfl
    rw [funext he]
    exact measurable_measure_prodMk_left (hm hs)

theorem ginibreFrameConditionedRowKernel_apply (K : Matrix J J ℂ) (hK : K.PosDef) (p : D) :
    ginibreFrameConditionedRowKernel (k:=k) K hK p =
      (gaussianProperComplex (ginibreFrameConditionalRowCovariance K p.1 p.2)).map
        (ginibreComplexRowRealificationEquiv n k).symm := rfl

instance isMarkovKernel_ginibreFrameConditionedRowKernel (K : Matrix J J ℂ) (hK : K.PosDef) :
    IsMarkovKernel (ginibreFrameConditionedRowKernel (k:=k) K hK) := by
  constructor
  intro p
  rw [ginibreFrameConditionedRowKernel_apply]
  have : IsProbabilityMeasure (gaussianProperComplex (ginibreFrameConditionalRowCovariance K p.1 p.2)) := by
    unfold gaussianProperComplex
    infer_instance
  exact (Measure.isProbabilityMeasure_map_iff
    (ginibreComplexRowRealificationEquiv n k).symm.measurable.aemeasurable).mpr inferInstance

end NHBandPoisson
