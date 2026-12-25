module

public import NHBandPoisson.GinibreWishartQuadraticLaw
public import NHBandPoisson.SchurFlagDeterminantBounds
public import NHBandPoisson.HermitianConeTraceBounds
public import NHBandPoisson.GinibreRedistributedPolarIntegral

/-! The trace Gamma law and estimates for growing moments of the Wishart radii. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k r : ℕ}
local notation "F" => Fin k
local notation "J" => Fin r
local notation "M" => Matrix F F ℂ

private theorem map_complexWishartLaw_trace (hk : 0 < k) (hr : 0 < r) :
    (complexWishartLaw r k).map (fun R : M ↦ R.trace.re) = gammaMeasure (k*r) 1 := by
  let g := circularGaussian (1/2)
  let d := k*r-1
  have hd : d+1=k*r := Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.mul_pos hk hr))
  let e : Fin (d+1) ≃ F × J := Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod,Fintype.card_fin,hd])
  let f (G : Matrix F J ℂ) (i : Fin (d+1)) := G (e i).1 (e i).2
  let E := entryGroupsMeasurableEquiv (X := ℂ) (Equiv.sigmaEquivProd F J).symm
  have hE := measurePreserving_entryGroups (X := ℂ) (Equiv.sigmaEquivProd F J).symm g
  have hp := (measurePreserving_piCongrLeft (fun _ : Fin (d+1) ↦ g) e.symm).comp (hE.symm E)
  have hFun : (⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin (d+1) ↦ ℂ) e.symm) ∘ ⇑E.symm)=f := by
    funext G i
    change MeasurableEquiv.piCongrLeft (fun _ : Fin (d+1) ↦ ℂ) e.symm (E.symm G) i = _
    calc
      _ = MeasurableEquiv.piCongrLeft (fun _ : Fin (d+1) ↦ ℂ) e.symm (E.symm G) (e.symm (e i)) := by
        rw [e.symm_apply_apply]
      _ = E.symm G (e i) := MeasurableEquiv.piCongrLeft_apply_apply _ _ _
      _ = f G i := rfl
  rw [hFun] at hp
  change MeasurePreserving f (circularGaussianRowArrayLaw F J (1/2))
    (Measure.pi (fun _ : Fin (d+1) ↦ circularGaussian (1/2))) at hp
  have hTr : (fun R : M ↦ R.trace.re) ∘ complexWishartColumnGram =
      directionLengthSq ∘ f := by
    funext G
    change (Gᵀᴴ*Gᵀ).trace.re = directionLengthSq (f G)
    rw [trace_re_conjTranspose_mul_eq_sum_directionLengthSq]
    unfold directionLengthSq f
    rw [Equiv.sum_comp e (fun p : F × J ↦ ‖G p.1 p.2‖^2),Fintype.sum_prod_type]
    exact Finset.sum_comm
  have hT : Measurable (fun R : M ↦ R.trace.re) :=
    Complex.continuous_re.measurable.comp continuous_id.matrix_trace.measurable
  unfold complexWishartLaw
  rw [Measure.map_map hT continuous_complexWishartColumnGram.measurable,hTr,
    ← Measure.map_map continuous_directionLengthSq.measurable hp.measurable,hp.map_eq,
    standardGaussianBlockMass_map]
  have hd' : (d:ℝ)+1=(k:ℝ)*(r:ℝ) := by exact_mod_cast hd
  rw [hd']

/-- A width-scaled trace is Gamma with shape equal to the total number of Gaussian entries. -/
theorem map_ginibreScaledWishartLaw_trace (hk : 0 < k) (hr : 0 < r) (w : ℝ) (hw : 0 < w) :
    (ginibreScaledWishartLaw w r k).map (fun R ↦ w*R.trace.re) = gammaMeasure (k*r) 1 := by
  let S (R : M) := (w⁻¹:ℝ) • R
  let T (R : M) := w*R.trace.re
  have hS : Measurable S := (continuous_id.const_smul w⁻¹).measurable
  have hT : Measurable T := (Complex.continuous_re.comp continuous_id.matrix_trace).const_mul w |>.measurable
  have hEq : T ∘ S = fun R ↦ R.trace.re := by
    funext R
    change w*((w⁻¹:ℝ) • R).trace.re = _
    rw [Matrix.trace_smul,Complex.smul_re,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hw.ne',one_mul]
  unfold ginibreScaledWishartLaw
  change ((complexWishartLaw r k).map S).map T = _
  rw [Measure.map_map hT hS,hEq]
  exact map_complexWishartLaw_trace hk hr

theorem lintegral_exp_ginibreScaledWishartLaw_trace (hk : 0 < k) (hr : 0 < r)
    (w : ℝ) (hw : 0 < w) (a : ℝ) (ha : a < w) :
    (∫⁻ R : M, ENNReal.ofReal (Real.exp (a*R.trace.re)) ∂ginibreScaledWishartLaw w r k) =
      ENNReal.ofReal (((1-a/w)⁻¹)^(k*r)) := by
  let f (t : ℝ) := ENNReal.ofReal (Real.exp ((a/w)*t))
  let T (R : M) := w*R.trace.re
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp (measurable_id.const_mul _))
  have hT : Measurable T := (Complex.continuous_re.comp continuous_id.matrix_trace).const_mul w |>.measurable
  have hEq : (fun R : M ↦ ENNReal.ofReal (Real.exp (a*R.trace.re))) = f ∘ T := by
    funext R
    simp only [f,T,Function.comp_apply,← mul_assoc,div_mul_cancel₀ _ hw.ne']
  rw [hEq,show (∫⁻ R : M, (f ∘ T) R ∂ginibreScaledWishartLaw w r k) =
    ∫⁻ t, f t ∂(ginibreScaledWishartLaw w r k).map T from (lintegral_map hf hT).symm,
    map_ginibreScaledWishartLaw_trace hk hr w hw]
  have h := lintegral_exp_neg_mul_realShapeGamma
    (a:=(k*r:ℕ)) (r:=1) (u:= -(a/w)) (by exact_mod_cast Nat.mul_pos hk hr) zero_lt_one
    (by have hh := (div_lt_one hw).mpr ha; linarith)
  rw [Real.rpow_natCast] at h
  simpa only [f,neg_neg,sub_eq_add_neg,one_div,Nat.cast_mul] using h

private theorem ginibreWishart_trace_exponential_bound (r m : ℕ) (hr : 0 < r) (hm : 2*m ≤ r) :
    ((1-(m:ℝ)/(r:ℝ))⁻¹)^(k*r) ≤ Real.exp (2*(k:ℝ)*(m:ℝ)) := by
  let a : ℝ := (m:ℝ)/(r:ℝ)
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have ha : 0 ≤ a := by positivity
  have ha' : a ≤ 1/2 := by
    apply (div_le_iff₀ hr').mpr
    have hh : 2*(m:ℝ) ≤ r := by exact_mod_cast hm
    linarith
  have hBase : 0 < 1-a := by linarith
  have hInv : (1-a)⁻¹-1 = a/(1-a) := by
    field_simp
    ring
  have hLog : Real.log ((1-a)⁻¹) ≤ 2*a := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hBase)
    rw [hInv] at h
    refine h.trans ((div_le_iff₀ hBase).mpr ?_)
    have hh := mul_le_mul_of_nonneg_right ha' ha
    nlinarith only [hh]
  change ((1-a)⁻¹)^(k*r) ≤ _
  rw [← Real.exp_log (inv_pos.mpr hBase),← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ ((k*r:ℕ):ℝ)*(2*a) := mul_le_mul_of_nonneg_left hLog (by positivity)
    _ = _ := by
      unfold a
      push_cast
      field_simp

/-- Growing powers of the entry norm have an exponential cost in the power, uniformly in width. -/
theorem lintegral_ginibreScaledWishartLaw_one_add_norm_pow_le
    (hk : 0 < k) (hkr : k ≤ r) (m : ℕ) (hm : 2*m ≤ r) :
    (∫⁻ R : M, ENNReal.ofReal ((1+‖R‖)^m) ∂ginibreScaledWishartLaw (r:ℝ) r k) ≤
      ENNReal.ofReal (Real.exp (2*(k:ℝ)*(m:ℝ))) := by
  have hr : 0 < r := hk.trans_le hkr
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hm' : (m:ℝ) < (r:ℝ) := by
    have hh : 2*(m:ℝ) ≤ r := by exact_mod_cast hm
    linarith
  have hPD : ∀ᵐ R ∂ginibreScaledWishartLaw (r:ℝ) r k, R.PosDef := by
    have hw : (0:ℝ≥0) < (r:ℝ≥0) := by exact_mod_cast hr
    simpa only [NNReal.coe_natCast] using ae_ginibreScaledWishartLaw_posDef_of_le (k:=k) (r:ℝ≥0) hw hkr
  calc
    _ ≤ ∫⁻ R : M, ENNReal.ofReal (Real.exp ((m:ℝ)*R.trace.re)) ∂ginibreScaledWishartLaw (r:ℝ) r k := by
      apply lintegral_mono_ae
      filter_upwards [hPD] with R hR
      have hn : ‖R‖ ≤ R.trace.re := (Matrix.norm_le_iff
        (Complex.nonneg_iff.mp hR.posSemidef.trace_nonneg).1).mpr (norm_apply_le_trace_re_of_posDef hR)
      apply ENNReal.ofReal_le_ofReal
      have h1 : 1+‖R‖ ≤ Real.exp R.trace.re := (add_le_add_right hn 1).trans
        (by simpa only [add_comm] using Real.add_one_le_exp R.trace.re)
      exact (pow_le_pow_left₀ (by positivity) h1 m).trans_eq (Real.exp_nat_mul _ _).symm
    _ = ENNReal.ofReal (((1-(m:ℝ)/(r:ℝ))⁻¹)^(k*r)) :=
      lintegral_exp_ginibreScaledWishartLaw_trace hk hr (r:ℝ) hr' m hm'
    _ ≤ _ := ENNReal.ofReal_le_ofReal (ginibreWishart_trace_exponential_bound (k:=k) r m hr hm)

/-- Independence gives the same growing-moment estimate for the largest radius, up to the site count. -/
theorem lintegral_ginibreWishart_field_one_add_maxNorm_pow_le {I : Type*} [Fintype I] [Nonempty I]
    (hk : 0 < k) (hkr : k ≤ r) (m : ℕ) (hm : 2*m ≤ r) :
    (∫⁻ R : I → M, ENNReal.ofReal ((1+‖R‖)^m)
      ∂Measure.pi (fun _ : I ↦ ginibreScaledWishartLaw (r:ℝ) r k)) ≤
      (Fintype.card I:ℝ≥0∞)*ENNReal.ofReal (Real.exp (2*(k:ℝ)*(m:ℝ))) := by
  let ν := ginibreScaledWishartLaw (r:ℝ) r k
  let μ := Measure.pi (fun _ : I ↦ ν)
  let f (R : M) := ENNReal.ofReal ((1+‖R‖)^m)
  let _ : IsProbabilityMeasure ν := by
    have hf : Measurable (fun R : M ↦ (((r:ℝ)⁻¹):ℝ) • R) :=
      (continuous_id.const_smul (r:ℝ)⁻¹).measurable
    exact (Measure.isProbabilityMeasure_map_iff (μ := complexWishartLaw r k)
      hf.aemeasurable).mpr inferInstance
  have hC : Continuous (fun R : M ↦ (1+‖R‖)^m) :=
    (continuous_const.add continuous_norm).pow m
  have hf : Measurable f := ENNReal.measurable_ofReal.comp hC.measurable
  have hPoint (R : I → M) : ENNReal.ofReal ((1+‖R‖)^m) ≤ ∑ i, f (R i) := by
    obtain ⟨i,hi,hMax⟩ := Finset.exists_max_image Finset.univ (fun j : I ↦ ‖R j‖) Finset.univ_nonempty
    have hNorm : ‖R‖ ≤ ‖R i‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg (R i))).mpr (fun j ↦ hMax j (Finset.mem_univ j))
    calc
      _ ≤ f (R i) := ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (by positivity) (add_le_add_right hNorm 1) m)
      _ ≤ _ := Finset.single_le_sum (fun j _ ↦ bot_le (a:=f (R j))) hi
  change (∫⁻ R : I → M, ENNReal.ofReal ((1+‖R‖)^m) ∂μ) ≤ _
  calc
    _ ≤ ∫⁻ R : I → M, ∑ i, f (R i) ∂μ := lintegral_mono hPoint
    _ = ∑ i : I, ∫⁻ R : I → M, f (R i) ∂μ := by
      rw [lintegral_finsetSum]
      exact fun i _ ↦ hf.comp (measurable_pi_apply i)
    _ ≤ ∑ _i : I, ENNReal.ofReal (Real.exp (2*(k:ℝ)*(m:ℝ))) := by
      apply Finset.sum_le_sum
      intro i _
      have hp := measurePreserving_eval (μ := fun _ : I ↦ ν) i
      rw [← lintegral_map hf hp.measurable,hp.map_eq]
      exact lintegral_ginibreScaledWishartLaw_one_add_norm_pow_le hk hkr m hm
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end NHBandPoisson
