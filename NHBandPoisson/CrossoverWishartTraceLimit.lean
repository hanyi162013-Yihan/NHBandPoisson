module

public import NHBandPoisson.GinibreWishartCenteredTrace
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The linear radial term in the markless extensive determinant
averages exactly under the product Wishart law. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

def crossoverWishartTraceLog (k W L : ℕ) (a : ℝ) : ℝ :=
  (k:ℝ)*(L:ℝ)*(W:ℝ)*(-Real.log (1-a/W)-a/W)

theorem lintegral_exp_ginibreWishartCenteredTrace_eq {k W : ℕ}
    (hk : 0<k) (hW : 0<W) {a : ℝ} (ha : a<(W:ℝ)) :
    (∫⁻ R : M[k], ENNReal.ofReal (Real.exp (a*ginibreWishartCenteredTrace R))
      ∂ginibreScaledWishartLaw W W k)=
        ENNReal.ofReal (Real.exp (crossoverWishartTraceLog k W 1 a)) := by
  have hW' : 0<(W:ℝ) := by exact_mod_cast hW
  have h₀ : 0<1-a/(W:ℝ) := sub_pos.mpr ((div_lt_one hW').mpr ha)
  have hEq (R : M[k]) : ENNReal.ofReal (Real.exp (a*ginibreWishartCenteredTrace R))=
      ENNReal.ofReal (Real.exp (-a*(k:ℝ)))*ENNReal.ofReal (Real.exp (a*R.trace.re)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    unfold ginibreWishartCenteredTrace
    congr 2
    ring
  have hf : Measurable (fun R : M[k] ↦ ENNReal.ofReal (Real.exp (a*R.trace.re))) :=
    (Real.measurable_exp.comp ((Complex.continuous_re.comp continuous_id.matrix_trace).measurable.const_mul a)).ennreal_ofReal
  simp only [hEq]
  rw [lintegral_const_mul _ hf,lintegral_exp_ginibreScaledWishartLaw_trace hk hW W hW' a ha,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_log (inv_pos.mpr h₀),
    ← Real.exp_nat_mul,← Real.exp_add,Real.log_inv]
  congr 2
  unfold crossoverWishartTraceLog
  push_cast
  field_simp
  ring

theorem lintegral_exp_ginibreWishartFieldCenteredTrace_eq {J : Type*} [Fintype J]
    {k W : ℕ} (hk : 0<k) (hW : 0<W) {a : ℝ} (ha : a<(W:ℝ)) :
    (∫⁻ R : J→M[k], ENNReal.ofReal (Real.exp (a*ginibreWishartFieldCenteredTrace R))
      ∂Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W W k))=
        ENNReal.ofReal (Real.exp (crossoverWishartTraceLog k W (Fintype.card J) a)) := by
  unfold ginibreWishartFieldCenteredTrace
  rw [lintegral_exp_sum_ginibreWishartField measurable_ginibreWishartCenteredTrace,
    lintegral_exp_ginibreWishartCenteredTrace_eq hk hW ha,
    ← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
  congr 2
  unfold crossoverWishartTraceLog
  push_cast
  ring

theorem integral_exp_ginibreWishartFieldCenteredTrace_eq {J : Type*} [Fintype J]
    {k W : ℕ} (hk : 0<k) (hW : 0<W) {a : ℝ} (ha : a<(W:ℝ)) :
    (∫ R : J→M[k], Real.exp (a*ginibreWishartFieldCenteredTrace R)
      ∂Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W W k))=
        Real.exp (crossoverWishartTraceLog k W (Fintype.card J) a) := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun R ↦ Real.exp_nonneg _)
    (Real.measurable_exp.comp (measurable_ginibreWishartFieldCenteredTrace.const_mul a)).aestronglyMeasurable,
    lintegral_exp_ginibreWishartFieldCenteredTrace_eq hk hW ha,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)]

private theorem abs_centeredWishartLog_sub_quadratic_le {x : ℝ} (h : |x|≤1/2) :
    |-Real.log (1-x)-x-x^2/2|≤2*|x|^3 := by
  have hh := Real.abs_log_sub_add_sum_range_le (h.trans_lt (by norm_num)) 2
  have hTaylor : (∑ i ∈ Finset.range 2, x^(i+1)/((i:ℝ)+1))=x+x^2/2 := by
    norm_num [Finset.sum_range_succ]
  rw [hTaylor] at hh
  have hNeg : -Real.log (1-x)-x-x^2/2=-(x+x^2/2+Real.log (1-x)) := by ring
  rw [hNeg,abs_neg]
  refine hh.trans ?_
  change |x|^3/(1-|x|)≤2*|x|^3
  apply (div_le_iff₀ (by linarith)).mpr
  calc
    |x|^3=1*|x|^3 := (one_mul _).symm
    _≤(2*(1-|x|))*|x|^3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _=_ := by ring

theorem tendsto_crossoverWishartTraceLog (k : ℕ) (W L : ℕ→ℕ)
    (hW : Tendsto W atTop atTop) {τ : ℝ}
    (hAspect : Tendsto (fun n ↦ (L n:ℝ)/W n) atTop (𝓝 τ))
    (a : ℕ→ℝ) {a₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀)) :
    Tendsto (fun n ↦ crossoverWishartTraceLog k (W n) (L n) (a n)) atTop
      (𝓝 ((k:ℝ)*τ*a₀^2/2)) := by
  let w (n : ℕ) := (W n:ℝ)
  let x (n : ℕ) := a n/w n
  let v (n : ℕ) := (k:ℝ)*((L n:ℝ)/w n)*(a n)^2/2
  have hw : Tendsto w atTop atTop := tendsto_natCast_atTop_atTop.comp hW
  have hInv : Tendsto (fun n ↦ (w n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hw
  have hx : Tendsto x atTop (𝓝 0) := by
    simpa only [x,div_eq_mul_inv,mul_zero] using ha.mul hInv
  have hv : Tendsto v atTop (𝓝 ((k:ℝ)*τ*a₀^2/2)) :=
    ((hAspect.const_mul (k:ℝ)).mul (ha.pow 2)).div_const 2
  let E (n : ℕ) := 2*(k:ℝ)*((L n:ℝ)/w n)*|a n|^3/w n
  have hE : Tendsto E atTop (𝓝 0) := by
    have h := ((hAspect.const_mul (2*(k:ℝ))).mul (ha.abs.pow 3)).mul hInv
    simpa only [E,div_eq_mul_inv,mul_zero] using h
  have hErr : Tendsto (fun n ↦ crossoverWishartTraceLog k (W n) (L n) (a n)-v n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hE
    have hw₀ : ∀ᶠ n in atTop,0<w n := by
      filter_upwards [hw.eventually_ge_atTop 1] with n h
      exact (by norm_num : (0:ℝ)<1).trans_le h
    have hSmall : ∀ᶠ n in atTop,|x n|≤1/2 := hx.abs.eventually_le_const (by norm_num)
    filter_upwards [hw₀,hSmall] with n hn hxn
    have hwN : (W n:ℝ)≠0 := hn.ne'
    have he : crossoverWishartTraceLog k (W n) (L n) (a n)-v n=
        ((k:ℝ)*(L n:ℝ)*w n)*(-Real.log (1-x n)-x n-(x n)^2/2) := by
      dsimp only [crossoverWishartTraceLog,v,w,x]
      field_simp [hwN]
    rw [he,norm_mul,Real.norm_of_nonneg (by positivity),Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (abs_centeredWishartLog_sub_quadratic_le hxn) (by positivity)).trans_eq ?_
    rw [show |x n|=|a n|/w n by simp only [x,abs_div,abs_of_pos hn]]
    dsimp only [E]
    field_simp [hn.ne']
  simpa only [sub_add_cancel,zero_add] using hErr.add hv

theorem tendsto_integral_exp_ginibreWishartFieldCenteredTrace
    (k : ℕ) (hk : 0<k) (W L : ℕ→ℕ) (hW : Tendsto W atTop atTop)
    {τ : ℝ} (hAspect : Tendsto (fun n ↦ (L n:ℝ)/W n) atTop (𝓝 τ))
    (a : ℕ→ℝ) {a₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀)) :
    Tendsto (fun n ↦ ∫ R : Fin (L n)→M[k], Real.exp (a n*ginibreWishartFieldCenteredTrace R)
      ∂Measure.pi (fun _ : Fin (L n) ↦ ginibreScaledWishartLaw (W n) (W n) k)) atTop
      (𝓝 (Real.exp ((k:ℝ)*τ*a₀^2/2))) := by
  have h := Real.continuous_exp.continuousAt.tendsto.comp (tendsto_crossoverWishartTraceLog k W L hW hAspect a ha)
  have hb : ∀ᶠ n in atTop, a n<a₀+1 := ha.eventually (Iio_mem_nhds (lt_add_one _))
  have hW' : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hW
  apply h.congr'
  filter_upwards [hb,hW'.eventually_ge_atTop (a₀+1),hW.eventually_ge_atTop 1] with n hn hn' hpos
  rw [integral_exp_ginibreWishartFieldCenteredTrace_eq hk hpos (hn.trans_le hn'),Fintype.card_fin]
  rfl

end NHBandPoisson
