module

public import NHBandPoisson.GaussianBlockPolarLaw
public import NHBandPoisson.ComplexCoordinateScaling
public import NHBandPoisson.DeterminantPositivity
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! A Gaussian integral in free kernel coordinates equals a projected
ambient Gaussian expectation times its Gram volume factor. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure
open scoped BigOperators ENNReal NNReal Matrix ComplexConjugate ComplexOrder

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem lintegral_complexMatrix_mulVec (T : Matrix I I ℂ) (hT : T.det≠0)
    {F : (I → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F x)=ENNReal.ofReal (‖T.det‖^2)*∫⁻ x, F (T*ᵥx) := by
  let L := T.mulVecLin.restrictScalars ℝ
  let d := ‖T.det‖^2
  have hd : 0<d := sq_pos_of_pos (norm_pos_iff.mpr hT)
  have hdet : LinearMap.det L=d := by
    unfold L d
    rw [LinearMap.det_restrictScalars,Algebra.norm_complex_eq]
    change Complex.normSq (LinearMap.det T.mulVecLin)=_
    rw [Complex.normSq_eq_norm_sq]
    exact congrArg (fun t : ℂ ↦ ‖t‖^2) (LinearMap.det_toLin' T)
  have hm : Measurable (fun x ↦ T*ᵥx) := (continuous_const.matrix_mulVec continuous_id).measurable
  have hMap : (volume : Measure (I → ℂ)).map (fun x ↦ T*ᵥx)=ENNReal.ofReal d⁻¹ • volume := by
    change volume.map L=_
    rw [map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hdet]; exact hd.ne'),
      hdet,abs_inv,abs_of_pos hd]
  rw [← lintegral_map hF hm,hMap,lintegral_smul_measure,smul_eq_mul,← mul_assoc,
    ← ENNReal.ofReal_mul hd.le,mul_inv_cancel₀ hd.ne',ENNReal.ofReal_one,one_mul]

theorem directionLengthSq_mulVec_of_star_mul_eq_one (Q : Matrix I J ℂ)
    (hQ : Qᴴ*Q=1) (x : J → ℂ) : directionLengthSq (Q*ᵥx)=directionLengthSq x := by
  have hConj : (fun i ↦ conj ((Q*ᵥx) i))=(fun j ↦ conj (x j)) ᵥ* Qᴴ := by
    funext i
    simp only [Matrix.mulVec,Matrix.vecMul,dotProduct,_root_.map_sum,map_mul,Matrix.conjTranspose_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  apply Complex.ofReal_injective
  unfold directionLengthSq
  rw [← sum_mul_conj_eq_norm_sq,← sum_mul_conj_eq_norm_sq]
  change (Q*ᵥx)⬝ᵥ(fun i ↦ conj ((Q*ᵥx) i))=x⬝ᵥ(fun j ↦ conj (x j))
  rw [dotProduct_comm (Q*ᵥx),hConj,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,
    hQ,Matrix.vecMul_one,dotProduct_comm]

theorem exists_orthonormal_column_factor (B : Matrix I J ℂ) (hB : (Bᴴ*B).det≠0) :
    ∃ Q : Matrix I J ℂ, ∃ T : Matrix J J ℂ, Qᴴ*Q=1 ∧ Q*T=B ∧ Tᴴ*T=Bᴴ*B ∧ T.det≠0 := by
  obtain ⟨A,hA⟩ := exists_gram_of_posSemidef (Bᴴ*B) (Matrix.posSemidef_conjTranspose_mul_self B)
  let T := Aᴴ
  have hT : Tᴴ*T=Bᴴ*B := by simpa only [T,Matrix.conjTranspose_conjTranspose] using hA.symm
  have hDet : T.det≠0 := by
    intro hz
    apply hB
    rw [← hT,Matrix.det_mul,hz,mul_zero]
  have hu : IsUnit T.det := isUnit_iff_ne_zero.mpr hDet
  let Q := B*T⁻¹
  refine ⟨Q,T,?_,Matrix.nonsing_inv_mul_cancel_right T B hu,hT,hDet⟩
  unfold Q
  rw [Matrix.conjTranspose_mul]
  calc
    _=(T⁻¹)ᴴ*((Bᴴ*B)*T⁻¹) := by simp only [Matrix.mul_assoc]
    _=(T⁻¹)ᴴ*Tᴴ := by rw [← hT,Matrix.mul_nonsing_inv_cancel_right T _ hu]
    _=_ := by rw [← Matrix.conjTranspose_mul,Matrix.mul_nonsing_inv T hu,Matrix.conjTranspose_one]

omit [DecidableEq I] in
theorem lintegral_gaussianPi_eq_energy {σ : ℝ≥0} (hσ : 0<σ)
    {F : (I → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F x ∂Measure.pi (fun _ : I ↦ circularGaussian σ))=
      ENNReal.ofReal ((2*Real.pi*(σ:ℝ))⁻¹^Fintype.card I)*
        ∫⁻ x, ENNReal.ofReal (Real.exp (-directionLengthSq x/(2*(σ:ℝ))))*F x := by
  let s := 2*(σ:ℝ)
  let c := (2*Real.pi*(σ:ℝ))⁻¹
  let d (x : I → ℂ) := ∏ i, circularGaussianDensity σ (x i)
  have hd : Measurable d := Finset.measurable_fun_prod _ (fun i _ ↦
    (measurable_circularGaussianDensity σ).comp (measurable_pi_apply i))
  have hfin (_ : I) : IsFiniteMeasure ((volume : Measure ℂ).withDensity (circularGaussianDensity σ)) := by
    rw [← circularGaussian_eq_withDensity hσ.ne']
    infer_instance
  have hν : (Measure.pi fun _ : I ↦ circularGaussian σ)=volume.withDensity d := by
    simp_rw [circularGaussian_eq_withDensity hσ.ne']
    exact pi_eq_withDensity_prod (fun _ : I ↦ circularGaussianDensity _) (fun _ ↦
      measurable_circularGaussianDensity _) hfin
  have hD (x : I → ℂ) : d x=ENNReal.ofReal (c^Fintype.card I)*
      ENNReal.ofReal (Real.exp (-directionLengthSq x/s)) := by
    unfold d
    simp_rw [circularGaussianDensity_eq_ofReal hσ,circularGaussianDensityReal]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by positivity),Finset.prod_mul_distrib,
      Finset.prod_const,Finset.card_univ,← Real.exp_sum,← Finset.sum_div,Finset.sum_neg_distrib,
      ENNReal.ofReal_mul (by positivity)]
    rfl
  have hM : Measurable (fun x : I → ℂ ↦ ENNReal.ofReal (Real.exp (-directionLengthSq x/s))*F x) :=
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (continuous_directionLengthSq.measurable.neg.div_const s))).mul hF
  rw [hν,lintegral_withDensity_eq_lintegral_mul _ hd hF,← lintegral_const_mul _ hM]
  apply lintegral_congr
  intro x
  change d x*F x=_
  rw [hD,mul_assoc]

noncomputable def kernelCoordinateProjection (B : Matrix I J ℂ) : Matrix I I ℂ :=
  B*(Bᴴ*B)⁻¹*Bᴴ

theorem kernelCoordinateProjection_eq_orthonormal (B Q : Matrix I J ℂ) (T : Matrix J J ℂ)
    (hQ : Qᴴ*Q=1) (hB : Q*T=B) (hT : T.det≠0) :
    kernelCoordinateProjection B=Q*Qᴴ := by
  have hu : IsUnit T.det := isUnit_iff_ne_zero.mpr hT
  have hu' : IsUnit Tᴴ.det := by rw [Matrix.det_conjTranspose]; exact hu.map (starRingEnd ℂ)
  have hG : Bᴴ*B=Tᴴ*T := by
    rw [← hB,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Qᴴ,hQ,Matrix.one_mul]
  unfold kernelCoordinateProjection
  have he : (Tᴴ*T)⁻¹=T⁻¹*(Tᴴ)⁻¹ := Matrix.mul_inv_rev _ _
  rw [hG,he,← hB,Matrix.conjTranspose_mul]
  calc
    _=((Q*T)*T⁻¹)*((Tᴴ)⁻¹*(Tᴴ*Qᴴ)) := by simp only [Matrix.mul_assoc]
    _=_ := by rw [Matrix.mul_nonsing_inv_cancel_right T Q hu,
      Matrix.nonsing_inv_mul_cancel_left Tᴴ Qᴴ hu']

set_option maxHeartbeats 1300000 in
theorem lintegral_complexKernelGaussian {σ : ℝ≥0} (hσ : 0<σ)
    (B : Matrix I J ℂ) (hB : (Bᴴ*B).det≠0) {F : (I → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    ENNReal.ofReal (Bᴴ*B).det.re *
      (∫⁻ x : J → ℂ, ENNReal.ofReal (Real.exp (-directionLengthSq (B*ᵥx)/(2*(σ:ℝ))))*F (B*ᵥx))=
      ENNReal.ofReal ((2*Real.pi*(σ:ℝ))^Fintype.card J)*
        ∫⁻ x, F (kernelCoordinateProjection B*ᵥx) ∂Measure.pi (fun _ : I ↦ circularGaussian σ) := by
  obtain ⟨Q,T,hQ,hT,hG,hDet⟩ := exists_orthonormal_column_factor B hB
  let f (x : J → ℂ) := F (Q*ᵥx)
  let p := 2*Real.pi*(σ:ℝ)
  let g (x : J → ℂ) := ENNReal.ofReal (Real.exp (-directionLengthSq x/(2*(σ:ℝ))))*f x
  have hf : Measurable f := hF.comp (continuous_const.matrix_mulVec continuous_id).measurable
  have hg : Measurable g := (ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp (continuous_directionLengthSq.measurable.neg.div_const _))).mul hf
  have hp : 0<p := by unfold p; positivity
  have hd : (Bᴴ*B).det.re=‖T.det‖^2 := by
    rw [← hG,Matrix.det_mul,Matrix.det_conjTranspose,Complex.star_def,
      mul_comm (conj T.det),Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re]
  have he (x : J → ℂ) : g (T*ᵥx)=ENNReal.ofReal (Real.exp (-directionLengthSq (B*ᵥx)/(2*(σ:ℝ))))*F (B*ᵥx) := by
    have hv : B*ᵥx=Q*ᵥ(T*ᵥx) := by rw [← hT,Matrix.mulVec_mulVec]
    unfold g f
    rw [hv,directionLengthSq_mulVec_of_star_mul_eq_one Q hQ]
  rw [hd]
  have hI : (∫⁻ x : J → ℂ, ENNReal.ofReal (Real.exp (-directionLengthSq (B*ᵥx)/(2*(σ:ℝ))))*F (B*ᵥx))=
      ∫⁻ x, g (T*ᵥx) := lintegral_congr fun x ↦ (he x).symm
  rw [hI,← lintegral_complexMatrix_mulVec T hDet hg]
  have hMap := map_circularGaussian_pi_mulVec σ Qᴴ
    (by simpa only [Matrix.conjTranspose_conjTranspose] using hQ)
  have hm : Measurable (fun x ↦ Qᴴ*ᵥx) := (continuous_const.matrix_mulVec continuous_id).measurable
  rw [kernelCoordinateProjection_eq_orthonormal B Q T hQ hT hDet]
  simp_rw [← Matrix.mulVec_mulVec]
  change (∫⁻ x, g x)=ENNReal.ofReal (p^Fintype.card J)*
    ∫⁻ x, f (Qᴴ*ᵥx) ∂Measure.pi (fun _ : I ↦ circularGaussian σ)
  rw [← lintegral_map hf hm,hMap,lintegral_gaussianPi_eq_energy hσ hf,← mul_assoc,
    ← ENNReal.ofReal_mul (pow_nonneg hp.le _),inv_pow,mul_inv_cancel₀ (pow_ne_zero _ hp.ne'),
    ENNReal.ofReal_one,one_mul]

end NHBandPoisson
