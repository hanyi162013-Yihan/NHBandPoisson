module

public import NHBandPoisson.CrossoverRankTwoSchurSource
public import NHBandPoisson.KernelSphereFirstCoordinate
public import NHBandPoisson.ComplexMassVolume
public import NHBandPoisson.UnitaryHaarSymmetries

/-! The reciprocal rank-two pointwise pin precision has Haar average
exactly one, independently of the eigenvalues of the positive Gram. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ComplexOrder ENNReal NNReal

namespace NHBandPoisson

local notation "I" => Fin 2
local notation "M" => Matrix I I ℂ
local notation "U" => ComplexUnitary I

theorem lintegral_rankTwo_haar_first_sq (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ u : U, f (‖u.val 0 0‖^2) ∂complexUnitaryHaar I) = ∫⁻ t in Ioo (0:ℝ) 1, f t := by
  let row (u : U) (i : I) := star (u.val 0 i)
  let g (z : ℂ) := f (‖z‖^2)
  have hrow : Measurable row := by
    apply measurable_pi_iff.mpr
    intro i
    change Measurable (fun u : U ↦ star (u.val 0 i))
    have he : Continuous (fun u : U ↦ u.val 0 i) :=
      ((continuous_apply i).comp ((continuous_apply 0).comp (continuous_subtype_val : Continuous (fun u : U ↦ u.val))))
    exact (continuous_star.comp he).measurable
  have hg : Measurable g := hf.comp (continuous_norm.pow 2).measurable
  let μ := complexUnitaryHaar I
  have hrowMap : μ.map row = kernelSphereLaw I := map_complexUnitaryHaar_conjugated_row_eq_kernelSphereLaw 0
  have hh := lintegral_kernelSphere_firstCoordinate 0 hg
  change (∫⁻ v, g (v 0) ∂kernelSphereLaw I) = _ at hh
  rw [← hrowMap,lintegral_map (f := fun v : I → ℂ ↦ g (v 0)) (hg.comp (measurable_pi_apply 0)) hrow] at hh
  simp only [g,row,norm_star] at hh
  let j := (Iio (1:ℝ)).indicator f
  have hj : Measurable j := hf.indicator measurableSet_Iio
  have hDisk (z : ℂ) : kernelSphereFirstDensity 0 z * f (‖z‖^2) = ENNReal.ofReal Real.pi⁻¹*j (‖z‖^2) := by
    have hz : z ∈ Metric.ball (0:ℂ) 1 ↔ ‖z‖^2 < 1 := by
      rw [Metric.mem_ball,dist_zero_right]
      constructor <;> intro h <;> nlinarith [norm_nonneg z,sq_nonneg (‖z‖-1)]
    by_cases h : ‖z‖^2 < 1
    · simp [kernelSphereFirstDensity,indicator_of_mem (hz.mpr h),j,show ‖z‖^2 ∈ Iio (1:ℝ) from h]
    · simp [kernelSphereFirstDensity,indicator_of_notMem (mt hz.mp h),j,show ‖z‖^2 ∉ Iio (1:ℝ) from h]
  rw [hh]
  simp_rw [hDisk]
  rw [lintegral_const_mul (r := ENNReal.ofReal Real.pi⁻¹) (f := fun z : ℂ ↦ j (‖z‖^2)) (hj.comp (continuous_norm.pow 2).measurable),lintegral_squaredModulus_volume hj,
    ← mul_assoc,← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le),inv_mul_cancel₀ Real.pi_ne_zero,
    ENNReal.ofReal_one,one_mul,lintegral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    inter_comm,Ioi_inter_Iio]

private theorem lintegral_recip_affine {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (∫⁻ t in Ioo (0:ℝ) 1, ENNReal.ofReal (a*b/(t*a+(1-t)*b)^2))=1 := by
  let d (t : ℝ) := t*a+(1-t)*b
  have hp {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : 0<d t := by
    rcases eq_or_lt_of_le ht.1 with h|h
    · subst t; simpa [d] using hb
    · exact add_pos_of_pos_of_nonneg (mul_pos h ha) (mul_nonneg (sub_nonneg.mpr ht.2) hb.le)
  have hcont : ContinuousOn (fun t : ℝ ↦ a*b/(d t)^2) (Icc 0 1) :=
    continuousOn_const.div ((by fun_prop : Continuous d).continuousOn.pow 2) (fun t ht ↦ pow_ne_zero _ (hp ht).ne')
  have hInt : IntervalIntegrable (fun t ↦ a*b/(d t)^2) volume 0 1 := hcont.intervalIntegrable_of_Icc zero_le_one
  have hder (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun r : ℝ ↦ r*a/d r) (a*b/(d t)^2) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hd := (hasDerivAt_id t).mul_const a
    have hs := (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).mul_const b)
    have hh := hd.div (hd.add hs) (hp ht).ne'
    change HasDerivAt (fun r : ℝ ↦ r*a/d r)
      (((1*a)*d t-t*a*(1*a+(0-1)*b))/d t^2) t at hh
    convert hh using 1
    dsimp [d]
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hInt
  rw [intervalIntegral.integral_of_le zero_le_one] at hFTC
  have hEq : (∫ t in Ioc (0:ℝ) 1, a*b/(d t)^2)=1 := by
    simpa only [d,one_mul,sub_self,zero_mul,add_zero,div_self ha.ne',sub_zero,zero_div] using hFTC
  rw [restrict_Ioo_eq_restrict_Ioc]
  rw [← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hInt)
    (ae_of_all _ fun t ↦ div_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg _)),hEq,ENNReal.ofReal_one]

def crossoverSchurPinOrbitalPrecision (F : M) (u : U) : ℝ :=
  ((u.val*F*u.valᴴ) 0 0).re^2 / F.det.re

theorem crossoverSchurPinOrbitalPrecision_pos {F : M} (hF : F.PosDef) (u : U) :
    0 < crossoverSchurPinOrbitalPrecision F u := by
  have hV : IsUnit u.val := Unitary.isUnit_coe
  have hD : (u.val * F * star u.val).PosDef := hV.posDef_star_right_conjugate_iff.mpr hF
  exact div_pos (sq_pos_of_pos (Complex.pos_iff.mp (hD.diag_pos (i := 0))).1)
    (Complex.pos_iff.mp hF.det_pos).1

/-- One Haar rotation of a positive two-by-two Gram cancels the inverse
precision exactly. No condition number enters the identity. -/
theorem lintegral_inv_crossoverSchurPinOrbitalPrecision {F : M} (hF : F.PosDef) :
    (∫⁻ u : U, ENNReal.ofReal (crossoverSchurPinOrbitalPrecision F u)⁻¹ ∂complexUnitaryHaar I)=1 := by
  let e := hF.isHermitian.eigenvalues
  let V := hF.isHermitian.eigenvectorUnitary
  let D := Matrix.diagonal (fun i : I ↦ (e i:ℂ))
  have hSp : F = V.val*D*V.valᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply,Function.comp_def,Unitary.coe_star,Matrix.star_eq_conjTranspose,
      RCLike.ofReal_eq_complex_ofReal,V,D,e] using hF.isHermitian.spectral_theorem
  have hd : F.det.re = e 0*e 1 := by
    rw [hF.isHermitian.det_eq_prod_eigenvalues,Fin.prod_univ_two]
    change ((e 0:ℂ)*(e 1:ℂ)).re=_
    rw [← Complex.ofReal_mul,Complex.ofReal_re]
  have hrow (u : U) : ‖u.val 0 0‖^2+‖u.val 0 1‖^2=1 := by
    have hh := congrArg (fun B : M ↦ B 0 0) (complexUnitary_mul_conjTranspose u)
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,Matrix.one_apply_eq,
      Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq] at hh
    exact_mod_cast hh
  have hentry (u : U) : ((u.val*D*u.valᴴ) 0 0).re = ‖u.val 0 0‖^2*e 0+(1-‖u.val 0 0‖^2)*e 1 := by
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    simp only [D,Matrix.mul_diagonal,Matrix.conjTranspose_apply]
    have he (a : ℂ) (r : ℝ) : a*(r:ℂ)*star a = ((‖a‖^2*r:ℝ):ℂ) := by
      rw [mul_right_comm,Complex.star_def,Complex.mul_conj,Complex.sq_norm,Complex.ofReal_mul]
    simp only [he,Complex.add_re,Complex.ofReal_re]
    have h := hrow u
    linarith only [congrArg (fun t : ℝ ↦ t*e 1) h]
  let g (t : ℝ) := ENNReal.ofReal (e 0*e 1/(t*e 0+(1-t)*e 1)^2)
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hx (u : U) : ENNReal.ofReal (crossoverSchurPinOrbitalPrecision F u)⁻¹ = g (‖(u*V).val 0 0‖^2) := by
    have hc : u.val*F*u.valᴴ=(u*V).val*D*(u*V).valᴴ := by
      conv_lhs => rw [hSp]
      simp only [Submonoid.coe_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [crossoverSchurPinOrbitalPrecision,hc,hd,hentry,inv_div]
  simp_rw [hx]
  calc
    _ = ∫⁻ u : U, g (‖u.val 0 0‖^2) ∂complexUnitaryHaar I :=
      lintegral_mul_right_eq_self (μ := complexUnitaryHaar I) (fun u : U ↦ g (‖u.val 0 0‖^2)) V
    _ = _ := (lintegral_rankTwo_haar_first_sq g hg).trans (lintegral_recip_affine (hF.eigenvalues_pos 0)
      (hF.eigenvalues_pos 1))

end NHBandPoisson
