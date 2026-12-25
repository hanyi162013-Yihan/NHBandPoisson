module

public import NHBandPoisson.GinibreCircleHeatKernel
public import NHBandPoisson.GinibreCircleHeatLocal

/-! The wrapped heat kernel is finite, positive, and even at every
circle point. Finiteness follows from a Gaussian bound on all lifts. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {T : ℝ} [Fact (0<T)]

private theorem ginibreCircle_lift_square_lower {x : ℝ}
    (hx : |x| ≤ T/2) (n : ℤ) :
    (n.natAbs:ℝ)*T^2/4 ≤ (x+(n:ℝ)*T)^2 := by
  by_cases hn : n=0
  · subst n
    simpa using sq_nonneg x
  let N := (n.natAbs:ℝ)
  have hT : 0<T := Fact.out
  have hNA : |(n:ℝ)|=N := by
    rw [← Int.cast_abs]
    exact (Nat.cast_natAbs (α:=ℝ) n).symm
  have hN : 0≤N := by positivity
  have hN₁ : 1≤N := by
    unfold N
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn))
  have hShift : N*T≤|x+(n:ℝ)*T|+|x| := by
    calc
      _ = |(n:ℝ)*T| := by rw [abs_mul,hNA,abs_of_pos hT]
      _ = |(x+(n:ℝ)*T)+(-x)| := congrArg abs (by ring)
      _ ≤ _ := by simpa only [abs_neg] using abs_add_le (x+(n:ℝ)*T) (-x)
  have hLower : N*T/2≤|x+(n:ℝ)*T| := by
    linarith only [hShift,hx,mul_le_mul_of_nonneg_right hN₁ hT.le]
  have hSq := pow_le_pow_left₀ (by positivity : 0≤N*T/2) hLower 2
  rw [sq_abs] at hSq
  have hN₂ : N ≤ N^2 := by nlinarith only [mul_nonneg hN (sub_nonneg.mpr hN₁)]
  change N*T^2/4 ≤ _
  have h := mul_le_mul_of_nonneg_right hN₂ (sq_nonneg T)
  nlinarith only [h,hSq]

private theorem ginibreCircle_lift_pdf_le {x : ℝ} (hx : |x| ≤ T/2)
    (t : ℝ≥0) (n : ℤ) :
    gaussianPDF 0 t (x+n•T) ≤ gaussianPDF 0 t 0*
      (ENNReal.ofReal (Real.exp (-T^2/(8*(t:ℝ)))))^n.natAbs := by
  rw [zsmul_eq_mul,gaussianPDF,gaussianPDF,← ENNReal.ofReal_pow (Real.exp_nonneg _),
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  apply ENNReal.ofReal_le_ofReal
  simp only [gaussianPDFReal_def,sub_zero,zero_pow (by decide : (2:ℕ)≠0),neg_zero,
    zero_div,Real.exp_zero,mul_one,← Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have h := div_le_div_of_nonneg_right
    (neg_le_neg (ginibreCircle_lift_square_lower hx n)) (by positivity : 0≤2*(t:ℝ))
  refine h.trans_eq ?_
  ring

theorem ginibreCircleHeatKernel_ne_top (t : ℝ≥0) (ht : 0<t) (u : AddCircle T) :
    ginibreCircleHeatKernel T t u ≠ ⊤ := by
  let x := (AddCircle.measurableEquivIoc T (-T/2) u).val
  have hx₀ : (x : AddCircle T)=u := AddCircle.coe_equivIoc
  have hxI : x ∈ Set.Ioc (-T/2) (-T/2+T) := (AddCircle.measurableEquivIoc T _ u).property
  have hx : |x| ≤ T/2 := abs_le.mpr ⟨by linarith only [hxI.1],by linarith only [hxI.2]⟩
  let r := ENNReal.ofReal (Real.exp (-T^2/(8*(t:ℝ))))
  have hT : 0<T := Fact.out
  have htr : 0<(t:ℝ) := by exact_mod_cast ht
  have hr : r<1 := by
    unfold r
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr (pow_pos hT 2))
        (mul_pos (by norm_num) htr)))
  have hG : (1-r)⁻¹<⊤ := by
    rw [← ENNReal.tsum_geometric]
    exact tsum_geometric_lt_top.mpr hr
  have hSummable : (∑' n : ℤ, r^n.natAbs)<⊤ := by
    rw [tsum_ginibreCircle_int_geom]
    exact ENNReal.add_lt_top.mpr ⟨hG,ENNReal.mul_lt_top (hr.trans ENNReal.one_lt_top) hG⟩
  rw [← hx₀,ginibreCircleHeatKernel,ginibreCircleProjectedDensity_coe,
    ginibreCirclePeriodization_eq_int_sum hT.ne']
  have hD : (∑' n : ℤ, gaussianPDF 0 t (x+n•T)) ≤ gaussianPDF 0 t 0*(∑' n : ℤ, r^n.natAbs) := by
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun n ↦ ginibreCircle_lift_pdf_le hx t n
  have hG₀ : gaussianPDF 0 t 0<⊤ := ENNReal.ofReal_lt_top
  exact ((mul_le_mul_right hD _).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top hG₀ hSummable))).ne

theorem ginibreCircleHeatKernel_pos (t : ℝ≥0) (ht : 0<t) (u : AddCircle T) :
    0 < ginibreCircleHeatKernel T t u := by
  let x := (AddCircle.measurableEquivIoc T 0 u).val
  have hx : (x : AddCircle T)=u := AddCircle.coe_equivIoc
  have hT : 0<T := Fact.out
  rw [← hx,ginibreCircleHeatKernel,ginibreCircleProjectedDensity_coe,
    ginibreCirclePeriodization_eq_int_sum hT.ne']
  have hS : 0 < ∑' n : ℤ, gaussianPDF 0 t (x+n•T) := by
    refine (gaussianPDF_pos 0 ht.ne' x).trans_le ?_
    simpa only [zero_zsmul,add_zero] using
      (ENNReal.le_tsum (f:=fun n : ℤ ↦ gaussianPDF 0 t (x+n•T)) 0)
  exact pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr hT).ne' hS.ne')

theorem ginibreCircleHeatKernel_neg (t : ℝ≥0) (u : AddCircle T) :
    ginibreCircleHeatKernel T t (-u) = ginibreCircleHeatKernel T t u := by
  let x := (AddCircle.measurableEquivIoc T 0 u).val
  have hx : (x : AddCircle T)=u := AddCircle.coe_equivIoc
  have hT : 0<T := Fact.out
  have hEven (y : ℝ) : gaussianPDF 0 t (-y) = gaussianPDF 0 t y := by
    simp only [gaussianPDF_def,gaussianPDFReal_def,sub_zero,neg_sq]
  rw [← hx,← AddCircle.coe_neg,ginibreCircleHeatKernel,ginibreCircleHeatKernel,
    ginibreCircleProjectedDensity_coe,ginibreCircleProjectedDensity_coe,
    ginibreCirclePeriodization_eq_int_sum hT.ne',ginibreCirclePeriodization_eq_int_sum hT.ne']
  apply congrArg (ENNReal.ofReal T * ·)
  refine (tsum_congr fun n ↦ ?_).trans ((Equiv.neg ℤ).tsum_eq (fun n ↦ gaussianPDF 0 t (x+n•T)))
  change gaussianPDF 0 t (-x+n•T)=gaussianPDF 0 t (x+(-n)•T)
  rw [show -x+n•T=-(x+(-n)•T) by rw [neg_zsmul,neg_add_rev,neg_neg,add_comm],hEven]

theorem ginibreCircleHeatKernel_local_exp_bounds {x : ℝ} (hx : |x| ≤ T/4)
    (t : ℝ≥0) (ht : 0<t) (htSmall : (t:ℝ) ≤ T^2/8) :
    let g := ENNReal.ofReal T*gaussianPDF 0 t x
    g ≤ ginibreCircleHeatKernel T t (x : AddCircle T) ∧
      ginibreCircleHeatKernel T t (x : AddCircle T) ≤
        g*ENNReal.ofReal (Real.exp (16*(t:ℝ)/T^2)) := by
  intro g
  let v := T^2/(4*(t:ℝ))
  let r := Real.exp (-v)
  have hT : 0<T := Fact.out
  have ht₀ : 0<(t:ℝ) := by exact_mod_cast ht
  have hv : 2≤v := (le_div_iff₀ (by positivity)).mpr (by linarith only [htSmall])
  have hv₀ : 0<v := by linarith
  have hr₀ : 0≤r := Real.exp_nonneg _
  have hr : r≤v⁻¹ := by
    unfold r
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le hv₀ (by linarith only [Real.add_one_le_exp v])
  have hr₁ : r≤1/2 := hr.trans (by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hv)
  have hDen : 0<1-r := by linarith
  have hReal : (1-r)⁻¹+r*(1-r)⁻¹≤Real.exp (16*(t:ℝ)/T^2) := by
    have hInv : (1-r)⁻¹≤2 := by
      rw [← one_div]
      exact (div_le_iff₀ hDen).mpr (by linarith only [hr₁])
    have hrScale : r≤4*(t:ℝ)/T^2 := hr.trans_eq (by unfold v; rw [inv_div])
    calc
      _ = 1+2*r*(1-r)⁻¹ := by field_simp [hDen.ne']; ring
      _ ≤ 1+(2*r)*2 := by
        have h := mul_le_mul_of_nonneg_left hInv (by positivity : 0≤2*r)
        linarith only [h]
      _ ≤ 1+(2*(4*(t:ℝ)/T^2))*2 := by gcongr
      _ = 1+16*(t:ℝ)/T^2 := by ring
      _ ≤ _ := by linarith only [Real.add_one_le_exp (16*(t:ℝ)/T^2)]
  have hE : (1-ENNReal.ofReal r)⁻¹+ENNReal.ofReal r*(1-ENNReal.ofReal r)⁻¹ ≤
      ENNReal.ofReal (Real.exp (16*(t:ℝ)/T^2)) := by
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ hr₀,← ENNReal.ofReal_inv_of_pos hDen,
      ← ENNReal.ofReal_mul hr₀,← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hReal
  have he : r=Real.exp (-T^2/(4*(t:ℝ))) := by unfold r v; rw [neg_div]
  have h := ginibreCircleHeatDensity_local_bounds hx t ht
  unfold ginibreCircleHeatKernel
  refine ⟨mul_le_mul_right h.1 _,?_⟩
  have hUpper := h.2.trans (mul_le_mul_right (he ▸ hE) (gaussianPDF 0 t x))
  exact (mul_le_mul_right hUpper _).trans_eq (by unfold g; rw [mul_assoc])

end NHBandPoisson
