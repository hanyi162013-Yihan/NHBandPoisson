module

public import NHBandPoisson.KernelSphereLaw
public import NHBandPoisson.GaussianPolynomialLog

/-! Logarithmic moments of projections of the normalized Gaussian
direction. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal Matrix BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem integrable_norm_sq_circularGaussian (σ : ℝ≥0) :
    Integrable (fun z : ℂ ↦ ‖z‖^2) (circularGaussian σ) :=
  (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mp
    (memLp_two_id_circularGaussian σ)

theorem integrable_log_norm_circularGaussian {σ : ℝ≥0} (hσ : 0<σ) :
    Integrable (fun z : ℂ ↦ Real.log ‖z‖) (circularGaussian σ) := by
  apply integrable_log_norm_of_parts _ id measurable_id
  · have h (z : ℂ) : positiveLogNorm z≤1+ENNReal.ofReal (‖z‖^2) := by
      rw [positiveLogNorm,← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      by_cases hz : z=0
      · simp [hz]
      · have hLog := Real.log_le_sub_one_of_pos (norm_pos_iff.mpr hz)
        nlinarith [sq_nonneg (‖z‖-1)]
    refine (lintegral_mono h).trans_lt ?_
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_circularGaussian σ)
        (Filter.Eventually.of_forall fun z ↦ sq_nonneg ‖z‖)]
    exact ENNReal.add_lt_top.mpr ⟨by simp,ENNReal.ofReal_lt_top⟩
  · have h := lintegral_negativeLogNorm_gaussian_sub_le hσ 0
    exact (by simpa only [sub_zero] using h : (∫⁻ z, negativeLogNorm z ∂circularGaussian σ)≤
      gaussianNegativeLogBound σ).trans_lt ENNReal.ofReal_lt_top

omit [DecidableEq I] in
theorem ae_circularGaussianPi_coordinate_ne_zero (j : I) {σ : ℝ≥0} (hσ : 0<σ) :
    ∀ᵐ x ∂Measure.pi (fun _ : I ↦ circularGaussian σ), x j≠0 := by
  let ν := circularGaussian σ
  let : NullSingletonClass ν := by
    unfold ν
    rw [circularGaussian_eq_withDensity hσ.ne']
    infer_instance
  have h : ∀ᵐ x ∂ν, x≠(0:ℂ) := by rw [ae_iff]; simp
  exact (measurePreserving_eval (μ := fun _ : I ↦ ν) j).quasiMeasurePreserving.ae h

omit [DecidableEq I] in
theorem integrable_log_sqrt_directionLengthSq_gaussian (j : I) {σ : ℝ≥0} (hσ : 0<σ) :
    Integrable (fun x : I → ℂ ↦ Real.log (Real.sqrt (directionLengthSq x)))
      (Measure.pi (fun _ : I ↦ circularGaussian σ)) := by
  let μ := circularGaussian σ
  let ν := Measure.pi (fun _ : I ↦ μ)
  have hInt (f : ℂ → ℝ) (hf : Measurable f) (h : Integrable f μ) (i : I) :
      Integrable (fun x : I → ℂ ↦ f (x i)) ν := by
    have hm := measurePreserving_eval (μ := fun _ : I ↦ μ) i
    exact (integrable_map_measure hf.aestronglyMeasurable hm.measurable.aemeasurable).mp
      (hm.map_eq.symm ▸ h)
  have hCoord : Integrable (fun x : I → ℂ ↦ Real.log ‖x j‖) ν :=
    hInt _ (Real.measurable_log.comp continuous_norm.measurable)
      (integrable_log_norm_circularGaussian hσ) j
  have hMass : Integrable (directionLengthSq (I := I)) ν :=
    integrable_finsetSum _ fun i _ ↦ hInt _
      (continuous_norm.pow 2).measurable (integrable_norm_sq_circularGaussian σ) i
  refine (hCoord.norm.add hMass).mono'
    (Real.measurable_log.comp (Real.continuous_sqrt.comp continuous_directionLengthSq).measurable).aestronglyMeasurable ?_
  filter_upwards [ae_circularGaussianPi_coordinate_ne_zero j hσ] with x hx
  let R := Real.sqrt (directionLengthSq x)
  have hMassNonneg := directionLengthSq_nonneg x
  have hC : ‖x j‖≤R := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    (by rw [Real.sq_sqrt hMassNonneg]; exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖x i‖) (Finset.mem_univ j))
  have hR : 0<R := (norm_pos_iff.mpr hx).trans_le hC
  change ‖Real.log R‖≤‖Real.log ‖x j‖‖+directionLengthSq x
  by_cases h : R≤1
  · rw [Real.norm_of_nonpos (Real.log_nonpos hR.le h)]
    have hL := Real.log_le_log (norm_pos_iff.mpr hx) hC
    have h' := neg_le_abs (Real.log ‖x j‖)
    rw [← Real.norm_eq_abs] at h'
    linarith
  · rw [Real.norm_of_nonneg (Real.log_nonneg (le_of_not_ge h)),← Real.sq_sqrt hMassNonneg]
    have hL := Real.log_le_sub_one_of_pos hR
    nlinarith [sq_nonneg (R-1),norm_nonneg (Real.log ‖x j‖)]

omit [DecidableEq I] in
theorem ae_kernelSphereLaw_coordinate_ne_zero (j : I) :
    ∀ᵐ x ∂kernelSphereLaw I, x j≠0 := by
  unfold kernelSphereLaw
  change ∀ᵐ x ∂((Measure.pi (fun _ : I ↦ circularGaussian (1/2))).map normalizedGaussianDirection),
    x j∈({0}ᶜ : Set ℂ)
  apply (ae_map_iff measurable_normalizedGaussianDirection.aemeasurable
    ((measurableSet_singleton (0:ℂ)).compl.preimage (measurable_pi_apply j))).mpr
  filter_upwards [ae_circularGaussianPi_coordinate_ne_zero j (by norm_num : (0:ℝ≥0)<1/2)] with x hx
  have hm : 0<directionLengthSq x := (sq_pos_of_pos (norm_pos_iff.mpr hx)).trans_le
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖x i‖) (Finset.mem_univ j))
  change (↑((Real.sqrt (directionLengthSq x))⁻¹) : ℂ)*x j≠0
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr hm))) hx

omit [DecidableEq I] in
theorem integrable_log_kernelSphereLaw_coordinate (j : I) :
    Integrable (fun x : I → ℂ ↦ Real.log ‖x j‖) (kernelSphereLaw I) := by
  let ν := Measure.pi (fun _ : I ↦ circularGaussian (1/2))
  let f (x : I → ℂ) := Real.log ‖x j‖
  have hf : Measurable f := Real.measurable_log.comp (measurable_pi_apply j).norm
  have hC : Integrable f ν := by
    have h := measurePreserving_eval (μ := fun _ : I ↦ circularGaussian (1/2)) j
    exact (integrable_map_measure (Real.measurable_log.comp continuous_norm.measurable).aestronglyMeasurable
      h.measurable.aemeasurable).mp
      (h.map_eq.symm ▸ integrable_log_norm_circularGaussian (by norm_num : (0:ℝ≥0)<1/2))
  unfold kernelSphereLaw
  apply (integrable_map_measure hf.aestronglyMeasurable measurable_normalizedGaussianDirection.aemeasurable).mpr
  refine (hC.sub (integrable_log_sqrt_directionLengthSq_gaussian j (by norm_num : (0:ℝ≥0)<1/2))).congr ?_
  filter_upwards [ae_circularGaussianPi_coordinate_ne_zero j (by norm_num : (0:ℝ≥0)<1/2)] with x hx
  have hm : 0<directionLengthSq x := (sq_pos_of_pos (norm_pos_iff.mpr hx)).trans_le
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖x i‖) (Finset.mem_univ j))
  have hr := Real.sqrt_pos_of_pos hm
  change Real.log ‖x j‖-Real.log (Real.sqrt (directionLengthSq x)) =
    Real.log ‖(↑((Real.sqrt (directionLengthSq x))⁻¹) : ℂ)*x j‖
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hr.le),
    Real.log_mul (inv_ne_zero hr.ne') (norm_ne_zero_iff.mpr hx),Real.log_inv]
  ring

omit [DecidableEq I] in
theorem kernelSphereLaw_log_projection (j : I) (v : I → ℂ) (hv : 0<directionLengthSq v) :
    (∀ᵐ x ∂kernelSphereLaw I, directionInner v x≠0) ∧
    Integrable (fun x ↦ Real.log ‖directionInner v x‖) (kernelSphereLaw I) ∧
    (∫ x, Real.log ‖directionInner v x‖ ∂kernelSphereLaw I) =
      Real.log (Real.sqrt (directionLengthSq v))+
        ∫ x, Real.log ‖x j‖ ∂kernelSphereLaw I := by
  classical
  let ν := kernelSphereLaw I
  let R := Real.sqrt (directionLengthSq v)
  have hR : 0<R := Real.sqrt_pos_of_pos hv
  obtain ⟨U,hU,_,hProj⟩ := exists_unitary_projection j v hv
  let T (x : I → ℂ) := U*ᵥx
  have hT : MeasurePreserving T ν ν := kernelSphereLaw_measurePreserving_mulVec U hU
  have hN (x : I → ℂ) : ‖directionInner v x‖=R*‖T x j‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hR.le (norm_nonneg _))).mp
    rw [mul_pow,show R^2=directionLengthSq v from Real.sq_sqrt hv.le]
    exact (hProj x).symm
  have hNZ : ∀ᵐ x ∂ν, T x j≠0 := hT.quasiMeasurePreserving.ae (ae_kernelSphereLaw_coordinate_ne_zero j)
  have hLg : (fun x ↦ Real.log ‖directionInner v x‖) =ᵐ[ν]
      fun x ↦ Real.log R+Real.log ‖T x j‖ := by
    filter_upwards [hNZ] with x hx
    rw [hN,Real.log_mul hR.ne' (norm_ne_zero_iff.mpr hx)]
  let f (x : I → ℂ) := Real.log ‖x j‖
  have hf : Measurable f := Real.measurable_log.comp (measurable_pi_apply j).norm
  have hInt : Integrable f ν := integrable_log_kernelSphereLaw_coordinate j
  have hC : Integrable (fun x ↦ f (T x)) ν :=
    (integrable_map_measure hf.aestronglyMeasurable hT.measurable.aemeasurable).mp (hT.map_eq.symm ▸ hInt)
  refine ⟨?_,((integrable_const (Real.log R)).add hC).congr hLg.symm,?_⟩
  · filter_upwards [hNZ] with x hx
    exact norm_ne_zero_iff.mp (by rw [hN]; exact mul_ne_zero hR.ne' (norm_ne_zero_iff.mpr hx))
  · rw [integral_congr_ae hLg,integral_add (integrable_const _) hC,integral_const]
    have hMap : (∫ x, f x ∂ν.map T)=(∫ x, f (T x) ∂ν) :=
      integral_map hT.measurable.aemeasurable hf.aestronglyMeasurable
    rw [hT.map_eq] at hMap
    change ν.real Set.univ • Real.log R+(∫ x, f (T x) ∂ν)=Real.log R+∫ x, f x ∂ν
    rw [← hMap]
    simp [Measure.real,ν]

end NHBandPoisson
