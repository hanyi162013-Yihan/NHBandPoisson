module

public import NHBandPoisson.KernelPhaseMeasure
public import NHBandPoisson.UnitaryDirection

/-! A unitary-invariant direction law for the randomized omitted row. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal ComplexConjugate Matrix

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def normalizedGaussianDirection (v : I → ℂ) : I → ℂ :=
  (↑((Real.sqrt (directionLengthSq v))⁻¹) : ℂ) • v

omit [DecidableEq I] in
theorem measurable_normalizedGaussianDirection : Measurable (normalizedGaussianDirection (I := I)) := by
  unfold normalizedGaussianDirection
  exact (Complex.continuous_ofReal.measurable.comp
    (Real.continuous_sqrt.measurable.comp continuous_directionLengthSq.measurable).inv).smul measurable_id

omit [DecidableEq I] in
theorem directionLengthSq_normalizedGaussianDirection {v : I → ℂ} (hv : v ≠ 0) :
    directionLengthSq (normalizedGaussianDirection v) = 1 := by
  have hs : 0 < directionLengthSq v :=
    lt_of_le_of_ne (directionLengthSq_nonneg v) (Ne.symm (mt (directionLengthSq_eq_zero_iff v).mp hv))
  unfold normalizedGaussianDirection directionLengthSq
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  change ‖(↑((Real.sqrt (directionLengthSq v))⁻¹) : ℂ)‖^2 * directionLengthSq v = 1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_pow, Real.sq_sqrt hs.le, inv_mul_cancel₀ hs.ne']

/-- Distribution of a normalized standard complex Gaussian direction. -/
noncomputable def kernelSphereLaw (I : Type*) [Fintype I] : Measure (I → ℂ) :=
  (Measure.pi (fun _ : I ↦ circularGaussian (1/2))).map normalizedGaussianDirection

instance : IsProbabilityMeasure (kernelSphereLaw I) :=
  (Measure.isProbabilityMeasure_map_iff measurable_normalizedGaussianDirection.aemeasurable).mpr inferInstance

omit [DecidableEq I] in
theorem ae_kernelSphereLaw_length_eq_one [Nonempty I] :
    ∀ᵐ o ∂kernelSphereLaw I, directionLengthSq o = 1 := by
  have hM : MeasurableSet {o : I → ℂ | directionLengthSq o = 1} :=
    continuous_directionLengthSq.measurable (measurableSet_singleton _)
  have hσ : (1/2 : ℝ≥0) ≠ 0 := by norm_num
  let : NullSingletonClass (circularGaussian (1/2)) := by
    rw [circularGaussian_eq_withDensity hσ]
    infer_instance
  rw [kernelSphereLaw, ae_map_iff measurable_normalizedGaussianDirection.aemeasurable hM]
  have hne : ∀ᵐ x ∂Measure.pi (fun _ : I ↦ circularGaussian (1/2)), (x : I → ℂ) ≠ 0 := by
    rw [ae_iff]
    simpa using measure_singleton (μ := Measure.pi (fun _ : I ↦ circularGaussian (1/2))) (0 : I → ℂ)
  filter_upwards [hne] with x hx
  exact directionLengthSq_normalizedGaussianDirection hx

theorem kernelSphereLaw_measurePreserving_mulVec (U : Matrix I I ℂ) (hU : U * Uᴴ = 1) :
    MeasurePreserving (fun o ↦ U *ᵥ o) (kernelSphereLaw I) (kernelSphereLaw I) := by
  let T (o : I → ℂ) := U *ᵥ o
  have hT : Measurable T := (continuous_const.matrix_mulVec continuous_id).measurable
  refine ⟨hT, ?_⟩
  have he : T ∘ normalizedGaussianDirection = normalizedGaussianDirection ∘ T := by
    have hN (x : I → ℂ) : directionLengthSq (T x) = directionLengthSq x :=
      sum_norm_sq_mulVec_of_conjTranspose_mul_eq_one U (mul_eq_one_comm.mp hU) x
    funext x
    change U *ᵥ (((↑((Real.sqrt (directionLengthSq x))⁻¹) : ℂ)) • x) = _
    rw [Matrix.mulVec_smul]
    change _ = ((↑((Real.sqrt (directionLengthSq (T x)))⁻¹) : ℂ)) • T x
    rw [hN]
  change (kernelSphereLaw I).map T = _
  rw [kernelSphereLaw, Measure.map_map hT measurable_normalizedGaussianDirection, he,
    ← Measure.map_map measurable_normalizedGaussianDirection hT,
    show (Measure.pi (fun _ : I ↦ circularGaussian (1/2))).map T = _ from
      map_circularGaussian_pi_mulVec _ U hU]

theorem kernelSphereLaw_measurePreserving_signChange (s : I → Bool) :
    MeasurePreserving (signChangeDirection s) (kernelSphereLaw I) (kernelSphereLaw I) := by
  let v (i : I) := (coordinateSign s i : ℂ)
  let U := Matrix.diagonal v
  have hU : U * Uᴴ = 1 := by
    unfold U
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    change v i * conj (v i) = 1
    rw [show conj (v i) = v i from Complex.conj_ofReal _, ← pow_two, ← Complex.ofReal_pow,
      coordinateSign_sq, Complex.ofReal_one]
  have he : (fun o ↦ U *ᵥ o) = signChangeDirection s := by
    funext o i
    rw [show U = Matrix.diagonal v from rfl, Matrix.mulVec_diagonal]
    rfl
  rw [← he]
  exact kernelSphereLaw_measurePreserving_mulVec U hU

omit [DecidableEq I] in
theorem kernelSphereLaw_measurePreserving_permute (e : I ≃ I) :
    MeasurePreserving (fun (o : I → ℂ) i ↦ o (e i)) (kernelSphereLaw I) (kernelSphereLaw I) := by
  let T (o : I → ℂ) (i : I) := o (e i)
  have hT : Measurable T := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i)
  refine ⟨hT, ?_⟩
  have hp : (Measure.pi (fun _ : I ↦ circularGaussian (1/2))).map T =
      Measure.pi (fun _ : I ↦ circularGaussian (1/2)) := by
    have hm := (measurePreserving_piCongrLeft (fun _ : I ↦ circularGaussian (1/2)) e.symm).map_eq
    have he : (MeasurableEquiv.piCongrLeft (fun _ : I ↦ ℂ) e.symm : (I → ℂ) → I → ℂ) = T := by
      funext o i
      simpa only [Equiv.symm_apply_apply] using
        MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ : I ↦ ℂ) o (e i)
    rw [he] at hm
    exact hm
  have he : T ∘ normalizedGaussianDirection = normalizedGaussianDirection ∘ T := by
    have hℓ (o : I → ℂ) : directionLengthSq (T o) = directionLengthSq o :=
      e.sum_comp (fun i ↦ ‖o i‖^2)
    funext o i
    change (normalizedGaussianDirection o) (e i) = (normalizedGaussianDirection (T o)) i
    unfold normalizedGaussianDirection
    rw [hℓ]
    rfl
  change (kernelSphereLaw I).map T = _
  rw [kernelSphereLaw, Measure.map_map hT measurable_normalizedGaussianDirection, he,
    ← Measure.map_map measurable_normalizedGaussianDirection hT, hp]

end NHBandPoisson
