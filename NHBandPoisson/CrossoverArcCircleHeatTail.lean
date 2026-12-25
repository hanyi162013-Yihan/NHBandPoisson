module

public import NHBandPoisson.GinibreCircleHeatBounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-! A pointwise far-field bound for the unit-circle heat kernel used
in the short-arc coefficient and Palm separation estimates. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

def crossoverArcCircleHeatValue (t : ℝ≥0) (x : ℝ) : ℝ :=
  (ginibreCircleHeatKernel 1 t (x : AddCircle (1:ℝ))).toReal

theorem crossoverArcCircleHeatValue_nonneg (t : ℝ≥0) (x : ℝ) :
    0≤crossoverArcCircleHeatValue t x := ENNReal.toReal_nonneg

theorem crossoverArcCircleHeatValue_periodic (t : ℝ≥0) :
    Function.Periodic (crossoverArcCircleHeatValue t) 1 := by
  intro x
  unfold crossoverArcCircleHeatValue
  rw [AddCircle.coe_add_period]

private theorem crossoverArc_far_lift_square {x : ℝ} (hNear : |x|≤1/2) (hFar : 1/4≤|x|)
    (n : ℤ) : 1/32+(n.natAbs:ℝ)/8≤(x+(n:ℝ))^2 := by
  by_cases hn : n=0
  · subst n
    simp only [Int.natAbs_zero,Nat.cast_zero,Int.cast_zero,zero_div,add_zero]
    have hS := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/4) hFar 2
    rw [sq_abs] at hS
    linarith
  let N := (n.natAbs:ℝ)
  have hN : 1≤N := by
    unfold N
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn)
  have hAbs : |(n:ℝ)|=N := by rw [← Int.cast_abs]; exact (Nat.cast_natAbs (α:=ℝ) n).symm
  have hShift : N≤|x+(n:ℝ)|+|x| := by
    calc
      N = |(n:ℝ)| := hAbs.symm
      _ = |x+(n:ℝ)+(-x)| := congrArg abs (by ring)
      _ ≤ _ := by simpa only [abs_neg] using abs_add_le (x+(n:ℝ)) (-x)
  have hLower : N/2≤|x+(n:ℝ)| := by linarith
  have hSq := pow_le_pow_left₀ (by positivity : 0≤N/2) hLower 2
  rw [sq_abs] at hSq
  change 1/32+N/8≤_
  nlinarith only [hSq,hN,mul_nonneg (show 0≤N by positivity) (sub_nonneg.mpr hN)]

private theorem crossoverArc_int_geom_exp_le {t : ℝ≥0} (ht : 0<t) (hSmall : (t:ℝ)≤1/2) :
    (∑' n : ℤ, (ENNReal.ofReal (Real.exp (-1/(16*(t:ℝ)))))^n.natAbs) ≤ ENNReal.ofReal 17 := by
  have htR : 0<(t:ℝ) := by exact_mod_cast ht
  have hv : 1/8≤1/(16*(t:ℝ)) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hExp : Real.exp (-1/(16*(t:ℝ)))≤8/9 := by
    rw [show -1/(16*(t:ℝ))=-(1/(16*(t:ℝ))) by ring,Real.exp_neg,← one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith only [hv,Real.add_one_le_exp (1/(16*(t:ℝ)))]
  let r := ENNReal.ofReal (8/9)
  calc
    _ ≤ ∑' n : ℤ, r^n.natAbs := ENNReal.tsum_le_tsum (fun n ↦
      pow_le_pow_left' (ENNReal.ofReal_le_ofReal hExp) _)
    _ = _ := by
      rw [tsum_ginibreCircle_int_geom]
      unfold r
      rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub 1 (by norm_num),
        ← ENNReal.ofReal_inv_of_pos (by norm_num : 0<(1:ℝ)-8/9),
        ← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤8/9),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      norm_num

theorem crossoverArcCircleHeatValue_far_le {t : ℝ≥0} (ht : 0<t) (hSmall : (t:ℝ)≤1/2)
    {x : ℝ} (hNear : |x|≤1/2) (hFar : 1/4≤|x|) :
    crossoverArcCircleHeatValue t x≤
      17*(Real.sqrt (2*Real.pi*(t:ℝ)))⁻¹*Real.exp (-1/(64*(t:ℝ))) := by
  let c := (Real.sqrt (2*Real.pi*(t:ℝ)))⁻¹
  let B := c*Real.exp (-1/(64*(t:ℝ)))
  let r := ENNReal.ofReal (Real.exp (-1/(16*(t:ℝ))))
  have htR : 0<(t:ℝ) := by exact_mod_cast ht
  have hTerm (n : ℤ) : gaussianPDF 0 t (x+n•(1:ℝ))≤ENNReal.ofReal B*r^n.natAbs := by
    unfold r B
    rw [gaussianPDF,← ENNReal.ofReal_pow (Real.exp_nonneg _),← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    simp only [gaussianPDFReal_def,sub_zero,zsmul_eq_mul,mul_one]
    change c*Real.exp (-((x+(n:ℝ))^2)/(2*(t:ℝ)))≤
      c*Real.exp (-1/(64*(t:ℝ)))*Real.exp (-1/(16*(t:ℝ)))^n.natAbs
    rw [mul_assoc,← Real.exp_nat_mul,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by unfold c; positivity)
    apply Real.exp_le_exp.mpr
    have h := div_le_div_of_nonneg_right (neg_le_neg (crossoverArc_far_lift_square hNear hFar n))
      (by positivity : 0≤2*(t:ℝ))
    refine h.trans_eq ?_
    field_simp
    <;> ring
  have hBig : ginibreCircleHeatKernel 1 t (x : AddCircle (1:ℝ))≤ENNReal.ofReal (B*17) := by
    rw [ginibreCircleHeatKernel,ENNReal.ofReal_one,one_mul,ginibreCircleProjectedDensity_coe,
      ginibreCirclePeriodization_eq_int_sum one_ne_zero]
    calc
      _ ≤ ∑' n : ℤ, ENNReal.ofReal B*r^n.natAbs := ENNReal.tsum_le_tsum hTerm
      _ = ENNReal.ofReal B*(∑' n : ℤ,r^n.natAbs) := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal B*ENNReal.ofReal 17 :=
        mul_le_mul_right (crossoverArc_int_geom_exp_le ht hSmall) _
      _ = _ := (ENNReal.ofReal_mul (by unfold B c; positivity)).symm
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBig
  rw [ENNReal.toReal_ofReal (by unfold B c; positivity)] at hReal
  change (ginibreCircleHeatKernel 1 t (x : AddCircle (1:ℝ))).toReal≤17*c*Real.exp _
  exact hReal.trans_eq (by unfold B; ring)

theorem crossoverArcCircleHeatValue_inv_far_le {T x : ℝ} (hT : 2≤T)
    (hNear : |x|≤1/2) (hFar : 1/4≤|x|) :
    crossoverArcCircleHeatValue (Real.toNNReal T⁻¹) x≤
      17*Real.sqrt T*Real.exp (-T/64) := by
  have hT₀ : 0<T := by linarith
  have hInv : 0<T⁻¹ := inv_pos.mpr hT₀
  have hCo : (Real.toNNReal T⁻¹ : ℝ)=T⁻¹ := Real.coe_toNNReal _ hInv.le
  have hSmall : (Real.toNNReal T⁻¹ : ℝ)≤1/2 := by
    rw [hCo,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hT
  have h := crossoverArcCircleHeatValue_far_le (by exact_mod_cast hCo.symm ▸ hInv)
    hSmall hNear hFar
  rw [hCo,show -1/(64*T⁻¹)= -T/64 by field_simp] at h
  refine h.trans ?_
  gcongr
  rw [← Real.sqrt_inv]
  apply Real.sqrt_le_sqrt
  rw [show 2*Real.pi*T⁻¹=2*Real.pi/T by rw [div_eq_mul_inv],inv_div]
  exact div_le_self hT₀.le (by nlinarith [Real.pi_gt_three])

end NHBandPoisson
