module

public import NHBandPoisson.PoissonDirectionPin
public import NHBandPoisson.GaussianRowFrameHaarLaw
public import NHBandPoisson.ComplexUnitaryHaar

/-! A homogeneous test of a centered Gaussian null line has precisely
the same integral as the test of a standard Gaussian vector. Right
unitary invariance of the rows lets us average over the null line by Haar
measure, without selecting a measurable orthonormal basis. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Filter Set
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {K : Type*} [Fintype K] [DecidableEq K]

private theorem revisedCore_centered_homogeneous (p : K) (U : ComplexUnitary K)
    {f : (K → ℂ) → ℝ≥0∞} (hf : Measurable f)
    (h : ∀ c : ℂ, c ≠ 0 → ∀ v, f (c • v) = f v) :
    (∫⁻ Z, f (U.val *ᵥ directionNull Z) ∂directionArrayLaw p) =
      ∫⁻ Z, f (directionNull Z) ∂directionArrayLaw p := by
  have hu : MeasurePreserving (fun Z : DirectionArray p ↦ Z * U.valᴴ)
      (directionArrayLaw p) (directionArrayLaw p) :=
    measurePreserving_circularGaussianRowArray_mul_unitary _ U⁻¹
  have hm : ∀ᵐ Z ∂directionArrayLaw p, (directionMinor Z).det ≠ 0 := by
    simpa only [add_zero] using ae_directionMinor (0 : DirectionArray p)
  have hf' : Measurable (fun Z : DirectionArray p ↦ f (directionNull Z)) :=
    hf.comp (measurable_directionNull p)
  rw [← hu.lintegral_comp hf']
  apply lintegral_congr_ae
  filter_upwards [hm,hu.quasiMeasurePreserving.ae hm] with Z hZ hZU
  let v := U.val *ᵥ directionNull Z
  have hU : U.valᴴ *ᵥ v = directionNull Z := by
    unfold v
    rw [Matrix.mulVec_mulVec,complexUnitary_conjTranspose_mul,Matrix.one_mulVec]
  have hv : (Z * U.valᴴ) *ᵥ v = 0 := by
    rw [← Matrix.mulVec_mulVec,hU,directionNull_eq Z hZ]
  have he := directionNull_unique _ hZU v hv
  have hp : v p ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at he
    rw [he,Matrix.mulVec_zero] at hU
    have hh := congrFun hU p
    simp [directionNull] at hh
  exact (congrArg f he).trans (h _ hp _)

theorem revisedCore_centered_law (p : K) {f : (K → ℂ) → ℝ≥0∞} (hf : Measurable f)
    (h : ∀ c : ℂ, c ≠ 0 → ∀ v, f (c • v) = f v) :
    (∫⁻ Z, f (directionNull Z) ∂directionArrayLaw p) = ∫⁻ v, f v ∂directionGaussian K := by
  let : Nonempty K := ⟨p⟩
  let ν := complexUnitaryHaar K
  let μ := directionArrayLaw p
  have hnormalize (v : K → ℂ) : f (normalizedGaussianDirection v) = f v := by
    by_cases hv : v = 0
    · simp [hv,normalizedGaussianDirection]
    have hp : 0 < directionLengthSq v :=
      lt_of_le_of_ne (directionLengthSq_nonneg v) (Ne.symm (mt (directionLengthSq_eq_zero_iff v).mp hv))
    exact h _ (Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hp).ne')) _
  have hHaar (Z : DirectionArray p) :
      (∫⁻ U : ComplexUnitary K, f (U.val *ᵥ directionNull Z) ∂ν) =
        ∫⁻ v, f v ∂directionGaussian K := by
    let v := directionNull Z
    have hv : v ≠ 0 := by
      intro he
      have hh := congrFun he p
      simp [v,directionNull] at hh
    have hSphere := map_complexUnitaryHaar_mulVec_eq_kernelSphereLaw
      (directionLengthSq_normalizedGaussianDirection hv)
    have hm : Measurable (fun U : ComplexUnitary K ↦ U.val *ᵥ normalizedGaussianDirection v) :=
      (continuous_subtype_val.matrix_mulVec continuous_const).measurable
    calc
      _ = ∫⁻ U : ComplexUnitary K, f (U.val *ᵥ normalizedGaussianDirection v) ∂ν := by
        apply lintegral_congr
        intro U
        have he : U.val *ᵥ normalizedGaussianDirection v = normalizedGaussianDirection (U.val *ᵥ v) := by
          unfold normalizedGaussianDirection
          rw [Matrix.mulVec_smul,show directionLengthSq (U.val *ᵥ v)=directionLengthSq v from
            sum_norm_sq_mulVec_of_conjTranspose_mul_eq_one _ (complexUnitary_conjTranspose_mul U) v]
        rw [he,hnormalize]
      _ = ∫⁻ v, f v ∂kernelSphereLaw K := by
        rw [← hSphere,lintegral_map hf hm]
      _ = _ := by
        rw [kernelSphereLaw,lintegral_map hf measurable_normalizedGaussianDirection]
        exact lintegral_congr hnormalize
  have hc : Continuous (fun x : ComplexUnitary K × (K → ℂ) ↦ x.1.val *ᵥ x.2) :=
    (continuous_subtype_val.comp continuous_fst).matrix_mulVec continuous_snd
  have hm : Measurable (fun x : ComplexUnitary K × DirectionArray p ↦
      f (x.1.val *ᵥ directionNull x.2)) :=
    hf.comp (hc.measurable.comp (measurable_fst.prodMk
      ((measurable_directionNull _).comp measurable_snd)))
  calc
    _ = ∫⁻ U : ComplexUnitary K, ∫⁻ Z, f (U.val *ᵥ directionNull Z) ∂μ ∂ν := by
      unfold μ
      simp_rw [revisedCore_centered_homogeneous p _ hf h]
      simp [ν]
    _ = _ := by
      rw [lintegral_lintegral_swap hm.aemeasurable]
      simp_rw [hHaar]
      simp [μ]

end NHBandPoisson
