module

public import NHBandPoisson.RectangularGaussianMatrixLaw

/-! An isotropic Gaussian is a product of scalar Gaussian coordinate laws. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory WithLp
open scoped NNReal Matrix

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I
local notation "M" => Matrix I I ℝ

theorem multivariateGaussian_zero_isotropic_eq_pi (v : ℝ≥0) :
    multivariateGaussian (0:E) ((v:ℝ) • (1:M)) =
      (Measure.pi (fun _ : I ↦ gaussianReal 0 v)).map (MeasurableEquiv.toLp 2 (I → ℝ)) := by
  let a := Real.sqrt (v:ℝ)
  let A : M := a • 1
  let C := rectangularEuclideanLinear A
  let e := MeasurableEquiv.toLp 2 (I → ℝ)
  let f (x : I → ℝ) (i : I) := a*x i
  have hA : A*Aᴴ=(v:ℝ) • (1:M) := by
    unfold A
    rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_one,star_trivial,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,← sq,
      Real.sq_sqrt v.coe_nonneg]
  have hC : (fun x : I → ℝ ↦ C (e x))=fun x ↦ e (f x) := by
    funext x
    apply PiLp.ext
    intro i
    change (rectangularEuclideanLinear A (WithLp.toLp 2 x)).ofLp i=a*x i
    rw [rectangularEuclideanLinear_apply]
    simp [A,Matrix.smul_mulVec]
  have hf : Measurable f := measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i)
  have hScalar : (gaussianReal 0 1).map (fun y : ℝ ↦ a*y)=gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    apply Subtype.ext
    exact Real.sq_sqrt v.coe_nonneg
  let _ (_ : I) : SigmaFinite ((gaussianReal 0 1).map (fun y : ℝ ↦ a*y)) := by
    rw [hScalar]
    infer_instance
  have hμ : (Measure.pi (fun _ : I ↦ gaussianReal 0 1)).map f =
      Measure.pi (fun _ : I ↦ gaussianReal 0 v) := by
    change (Measure.pi (fun _ : I ↦ gaussianReal 0 1)).map (fun x i ↦ (fun y : ℝ ↦ a*y) (x i)) = _
    rw [Measure.pi_map_pi (f:=fun _ : I ↦ fun y : ℝ ↦ a*y)
      (fun _ ↦ (measurable_const.mul measurable_id).aemeasurable)]
    simp only [hScalar]
  rw [← hA,← map_stdGaussian_rectangularEuclideanLinear A,
    ← show (Measure.pi (fun _ : I ↦ gaussianReal 0 1)).map e=stdGaussian E from map_pi_eq_stdGaussian,
    Measure.map_map C.continuous.measurable e.measurable,
    show C ∘ e=e ∘ f from hC,← Measure.map_map e.measurable hf,hμ]

end NHBandPoisson
