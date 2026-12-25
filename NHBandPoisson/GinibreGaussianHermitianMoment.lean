module

public import NHBandPoisson.GinibreWeightedExponentialMoments
public import NHBandPoisson.GaussianBlockMassLaw
public import NHBandPoisson.KernelSphereLaw
public import NHBandPoisson.GinibreRowConstraintDeterminant

/-! The centered Gaussian quadratic form of a Hermitian matrix has
the law of a weighted sum of independent centered exponentials. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

theorem map_circularGaussian_half_norm_sq :
    (circularGaussian (1/2)).map (fun x : ℂ ↦ ‖x‖^2)=gammaMeasure 1 1 := by
  let μ := Measure.pi (fun _ : Fin 1 ↦ circularGaussian (1/2))
  let e (x : Fin 1→ℂ) := x 0
  let S (z : ℂ) := ‖z‖^2
  have he : Measurable e := measurable_pi_apply 0
  have hS : Measurable S := continuous_norm.measurable.pow_const _
  have hMap : μ.map e=circularGaussian (1/2) :=
    (measurePreserving_eval (μ:=fun _ : Fin 1 ↦ circularGaussian (1/2)) 0).map_eq
  have hEq : S∘e=directionLengthSq := by
    funext x
    simp only [Function.comp_apply,S,e,directionLengthSq,Fin.sum_univ_one]
  rw [show (circularGaussian (1/2)).map S=_ from congrArg (Measure.map S) hMap.symm,
    Measure.map_map hS he,hEq]
  simpa only [Nat.cast_zero,zero_add] using standardGaussianBlockMass_map 0

variable {I : Type*} [Fintype I] [DecidableEq I]

def ginibreCenteredHermitianQuadratic (A : Matrix I I ℂ) (x : I→ℂ) : ℝ :=
  (star x ⬝ᵥ (A *ᵥ x)).re-A.trace.re

omit [DecidableEq I] in
theorem measurable_ginibreCenteredHermitianQuadratic (A : Matrix I I ℂ) :
    Measurable (ginibreCenteredHermitianQuadratic A) := by
  have hA : Continuous (fun x : I→ℂ ↦ A *ᵥ x) := continuous_const.matrix_mulVec continuous_id
  have hForm : Continuous (fun x : I→ℂ ↦ star x ⬝ᵥ (A *ᵥ x)) := by
    unfold dotProduct
    exact continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).star).mul ((continuous_apply i).comp hA)
  exact (Complex.continuous_re.measurable.comp hForm.measurable).sub_const _

set_option maxHeartbeats 6500000 in
theorem ginibreCenteredHermitianQuadratic_eq_eigenvalues (A : Matrix I I ℂ) (hA : A.IsHermitian)
    (x : I→ℂ) :
    let U := (hA.eigenvectorUnitary:Matrix I I ℂ)
    let y := Uᴴ *ᵥ x
    ginibreCenteredHermitianQuadratic A x=∑ i,hA.eigenvalues i*(‖y i‖^2-1) := by
  intro U y
  let D := Matrix.diagonal (fun i ↦ (hA.eigenvalues i:ℂ))
  have hSpec : A=U*D*Uᴴ := hA.spectral_theorem
  have hTrace : A.trace.re=∑ i,hA.eigenvalues i := by
    calc
      _ = (U*D*Uᴴ).trace.re := congrArg (fun M : Matrix I I ℂ ↦ M.trace.re) hSpec
      _ = _ := by
        rw [Matrix.trace_mul_comm (U*D) Uᴴ,← Matrix.mul_assoc,
          complexUnitary_conjTranspose_mul,Matrix.one_mul]
        simp only [D,Matrix.trace_diagonal,Complex.re_sum,Complex.ofReal_re]
  have hQuad : star x ⬝ᵥ (A *ᵥ x)=star y ⬝ᵥ (D *ᵥ y) := by
    rw [hSpec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    change star x ⬝ᵥ (U *ᵥ (D *ᵥ y))=_
    rw [Matrix.dotProduct_mulVec]
    unfold y
    rw [Matrix.star_mulVec,Matrix.conjTranspose_conjTranspose]
  have hPoint (i : I) : (star (y i)*((hA.eigenvalues i:ℂ)*y i)).re=
      hA.eigenvalues i*‖y i‖^2 := by
    have h := Complex.mul_conj (y i)
    change y i*star (y i)=_ at h
    rw [show star (y i)*((hA.eigenvalues i:ℂ)*y i)=(hA.eigenvalues i:ℂ)*(y i*star (y i)) by ring,
      h,Complex.normSq_eq_norm_sq,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re]
  unfold ginibreCenteredHermitianQuadratic
  rw [hTrace,hQuad]
  simp only [D,Matrix.mulVec_diagonal,dotProduct,Pi.star_apply,Complex.re_sum,hPoint,← Finset.sum_sub_distrib,mul_sub,mul_one]

set_option maxHeartbeats 8500000 in
theorem map_ginibreCenteredHermitianQuadratic_eq_weightedGamma
    (A : Matrix I I ℂ) (hA : A.IsHermitian) :
    (Measure.pi (fun _ : I ↦ circularGaussian (1/2))).map (ginibreCenteredHermitianQuadratic A)=
      (Measure.pi (fun _ : I ↦ gammaMeasure 1 1)).map (fun x : I→ℝ ↦ ∑ i,hA.eigenvalues i*(x i-1)) := by
  let μ := Measure.pi (fun _ : I ↦ circularGaussian (1/2))
  let ν := Measure.pi (fun _ : I ↦ gammaMeasure 1 1)
  let U := (hA.eigenvectorUnitary:Matrix I I ℂ)
  let T (x : I→ℂ) := Uᴴ *ᵥ x
  let S (x : I→ℂ) (i : I) := ‖x i‖^2
  let F (x : I→ℝ) := ∑ i,hA.eigenvalues i*(x i-1)
  have hT : Measurable T := (continuous_const.matrix_mulVec continuous_id).measurable
  have hS : Measurable S := measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).norm).pow_const _
  have hF : Measurable F := Finset.measurable_fun_sum _ fun i _ ↦
    ((measurable_pi_apply i).sub_const _).const_mul _
  have hRotate : μ.map T=μ :=
    map_circularGaussian_pi_mulVec _ Uᴴ (by rw [Matrix.conjTranspose_conjTranspose,complexUnitary_conjTranspose_mul])
  have hGamma : μ.map S=ν := by
    have hSigma (_ : I) : SigmaFinite ((circularGaussian (1/2)).map (fun x : ℂ ↦ ‖x‖^2)) := by
      rw [map_circularGaussian_half_norm_sq]
      let _ := isProbabilityMeasure_gammaMeasure (a:=1) (r:=1) zero_lt_one zero_lt_one
      infer_instance
    unfold μ S ν
    rw [Measure.pi_map_pi (f:=fun _ : I ↦ fun x : ℂ ↦ ‖x‖^2) (hμ:=hSigma)
      (fun _ ↦ (continuous_norm.measurable.pow_const _).aemeasurable),map_circularGaussian_half_norm_sq]
  change μ.map (ginibreCenteredHermitianQuadratic A)=ν.map F
  have he : ginibreCenteredHermitianQuadratic A=(F∘S)∘T :=
    funext (ginibreCenteredHermitianQuadratic_eq_eigenvalues A hA)
  rw [he,← Measure.map_map (hF.comp hS) hT,hRotate,← Measure.map_map hF hS,hGamma]

theorem lintegral_ginibreCenteredHermitianQuadratic_moment_le [Nonempty I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) (hContract : ∀ i,|hA.eigenvalues i|≤1) (m : ℕ) :
    let s := 2*Real.sqrt (Fintype.card I:ℝ)
    (∫⁻ x : I→ℂ,ENNReal.ofReal (|ginibreCenteredHermitianQuadratic A x/s|^m)
      ∂Measure.pi (fun _ : I ↦ circularGaussian (1/2)))≤
        (m.factorial:ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (1/2))) := by
  intro s
  let μ := Measure.pi (fun _ : I ↦ circularGaussian (1/2))
  let ν := Measure.pi (fun _ : I ↦ gammaMeasure 1 1)
  let f (x : ℝ) := ENNReal.ofReal (|x/s|^m)
  let T := ginibreCenteredHermitianQuadratic A
  let F (x : I→ℝ) := ∑ i,hA.eigenvalues i*(x i-1)
  have hf : Measurable f := ((continuous_abs.measurable.comp (measurable_id.div_const _)).pow_const _).ennreal_ofReal
  have hT : Measurable T := measurable_ginibreCenteredHermitianQuadratic A
  have hF : Measurable F := Finset.measurable_fun_sum _ fun i _ ↦
    ((measurable_pi_apply i).sub_const _).const_mul _
  change (∫⁻ x,f (T x) ∂μ)≤_
  have he := map_ginibreCenteredHermitianQuadratic_eq_weightedGamma A hA
  calc
    _ = ∫⁻ x,f x ∂μ.map T := (lintegral_map (μ:=μ) hf hT).symm
    _ = ∫⁻ x,f (F x) ∂ν := by
      rw [show μ.map T=ν.map F from he,lintegral_map hf hF]
    _ ≤ _ := lintegral_abs_pow_weighted_centeredGammaOne_le hA.eigenvalues hContract m

end NHBandPoisson
