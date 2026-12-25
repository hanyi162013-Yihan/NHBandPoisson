module

public import NHBandPoisson.CrossoverCenterWishartMoment
public import NHBandPoisson.GinibreWishartQuadraticMoments
public import NHBandPoisson.CrossoverRareDefectProduct
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The first-order Wishart moment correction cancels when the
determinant power equals the rank. The corresponding radial
normalization over the full ring tends to one. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

def crossoverCenterWishartMomentDerivative (k p : ℕ) : ℝ :=
  ∑ h : Fin k × Fin p, ((h.1.val:ℝ)+1+(h.2.val:ℝ)-(k:ℝ))

theorem crossoverCenterWishartMomentPolynomial_zero (k p : ℕ) :
    crossoverCenterWishartMomentPolynomial k p 0=1 := by
  simp [crossoverCenterWishartMomentPolynomial]

theorem hasDerivAt_crossoverCenterWishartMomentPolynomial (k p : ℕ) :
    HasDerivAt (crossoverCenterWishartMomentPolynomial k p) (crossoverCenterWishartMomentDerivative k p) 0 := by
  let a (h : Fin k × Fin p) : ℝ := (h.1.val:ℝ)+1+(h.2.val:ℝ)-(k:ℝ)
  have h (h : Fin k × Fin p) : HasDerivAt (fun x : ℝ ↦ 1+a h*x) (a h) 0 := by
    have h' := (hasDerivAt_const (0:ℝ) (1:ℝ)).add ((hasDerivAt_id (0:ℝ)).const_mul (a h))
    change HasDerivAt (fun x : ℝ ↦ 1+a h*x) (0+a h*1) 0 at h'
    simpa only [zero_add,mul_one] using h'
  have hp := HasDerivAt.fun_finsetProd (u:=Finset.univ) (fun h' _ ↦ h h')
  change HasDerivAt (fun x : ℝ ↦ ∏ h : Fin k × Fin p, (1+a h*x)) (∑ h, a h) 0
  simpa only [mul_zero, add_zero, Finset.prod_const_one, one_smul] using hp

theorem crossoverCenterWishartMomentDerivative_eq (k p : ℕ) :
    crossoverCenterWishartMomentDerivative k p = (k:ℝ)*p*((p:ℝ)-k)/2 := by
  let f (h : Fin k × Fin p) : ℝ := (h.1.val:ℝ)+1+(h.2.val:ℝ)-(k:ℝ)
  let e := Equiv.prodCongr (Fin.revPerm (n:=k)) (Fin.revPerm (n:=p))
  have hEq (h : Fin k × Fin p) : f (e h)= ((p:ℝ)-k)-f h := by
    have hi : h.1.val+1≤k := h.1.isLt
    have hj : h.2.val+1≤p := h.2.isLt
    change f (h.1.rev,h.2.rev) = _
    simp only [f, Fin.val_rev]
    have hI : (((k-(h.1.val+1):ℕ):ℝ)) = (k:ℝ)-((h.1.val:ℝ)+1) := by
      rw [Nat.cast_sub hi, Nat.cast_add, Nat.cast_one]
    have hJ : (((p-(h.2.val+1):ℕ):ℝ)) = (p:ℝ)-((h.2.val:ℝ)+1) := by
      rw [Nat.cast_sub hj, Nat.cast_add, Nat.cast_one]
    rw [hI,hJ]
    ring
  have hS := Equiv.sum_comp e f
  simp only [hEq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] at hS
  change (∑ h, f h) = _
  linarith only [hS]

theorem crossoverCenterWishartMomentDerivative_rank (k : ℕ) :
    crossoverCenterWishartMomentDerivative k k=0 := by
  rw [crossoverCenterWishartMomentDerivative_eq,sub_self,mul_zero,zero_div]

set_option maxHeartbeats 5300000 in
theorem tendsto_crossoverCenterWishartMomentPolynomial_pow
    (k p : ℕ) (W : ℕ → ℝ) (L : ℕ → ℕ) (hW : Tendsto W atTop atTop)
    {τ : ℝ} (hAspect : Tendsto (fun n ↦ (L n:ℝ)/W n) atTop (𝓝 τ)) :
    Tendsto (fun n ↦ crossoverCenterWishartMomentPolynomial k p (W n)⁻¹ ^ L n) atTop
      (𝓝 (Real.exp (τ*crossoverCenterWishartMomentDerivative k p))) := by
  let u n := (W n)⁻¹
  let M := crossoverCenterWishartMomentPolynomial k p
  let D := crossoverCenterWishartMomentDerivative k p
  have hD : HasDerivAt M D 0 := hasDerivAt_crossoverCenterWishartMomentPolynomial k p
  have hM₀ : M 0=1 := crossoverCenterWishartMomentPolynomial_zero k p
  have hM₀' : M 0≠0 := hM₀.trans_ne one_ne_zero
  have hu : Tendsto u atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hW
  have hW₀ : ∀ᶠ n in atTop, 0<W n := hW.eventually_gt_atTop 0
  have hu' : Tendsto u atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu
    filter_upwards [hW₀] with n hn
    exact Set.mem_compl_singleton_iff.mpr (inv_pos.mpr hn).ne'
  have hLog : HasDerivAt (fun x ↦ Real.log (M x)) D 0 := by
    simpa only [Function.comp_def,hM₀,inv_one,one_mul] using
      (Real.hasDerivAt_log hM₀').comp 0 hD
  have hSlope := hLog.tendsto_slope.comp hu'
  have hT : Tendsto (fun n ↦ (L n:ℝ)*Real.log (M (u n))) atTop (𝓝 (τ*D)) := by
    refine (hAspect.mul hSlope).congr' ?_
    filter_upwards [hW₀] with n hn
    simp only [Function.comp_apply,slope_def_field,hM₀,Real.log_one,sub_zero]
    unfold u
    field_simp [hn.ne']
  have hCont : Tendsto (fun n ↦ M (u n)) atTop (𝓝 1) := hM₀ ▸ hD.continuousAt.tendsto.comp hu
  refine (Real.continuous_exp.continuousAt.tendsto.comp hT).congr' ?_
  filter_upwards [hCont.eventually_const_lt zero_lt_one] with n hn
  change Real.exp ((L n:ℝ)*Real.log (M (u n))) = _
  rw [Real.exp_nat_mul,Real.exp_log hn]

theorem tendsto_toReal_lintegral_crossoverCenterWishartDeterminantProduct
    (k p : ℕ) (b L : ℕ → ℕ) (hb : Tendsto b atTop atTop)
    {τ : ℝ} (hAspect : Tendsto (fun n ↦ (L n:ℝ)/((b n+k:ℕ):ℝ)) atTop (𝓝 τ)) :
    let W (n : ℕ) := ((b n+k:ℕ):ℝ)
    let μ (n : ℕ) := Measure.pi (fun _ : Fin (L n) ↦ ginibreScaledWishartLaw (W n) (b n+k) k)
    Tendsto (fun n ↦ (∫⁻ x, ∏ i, ENNReal.ofReal ((x i).det.re^p) ∂μ n).toReal) atTop
      (𝓝 (Real.exp (τ*crossoverCenterWishartMomentDerivative k p))) := by
  intro W μ
  have hW : Tendsto W atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun _ ↦ Nat.le_add_right _ _) hb)
  refine (tendsto_crossoverCenterWishartMomentPolynomial_pow k p W L hW hAspect).congr' ?_
  filter_upwards [hb.eventually_ge_atTop 1] with n hn
  have hM : Measurable (fun A : Matrix (Fin k) (Fin k) ℂ ↦ ENNReal.ofReal (A.det.re^p)) :=
    ((Complex.continuous_re.comp continuous_id.matrix_det).pow p).measurable.ennreal_ofReal
  let : IsProbabilityMeasure (ginibreScaledWishartLaw (W n) (b n+k) k) :=
    isProbabilityMeasure_ginibreScaledWishartLaw_self k (b n+k)
  unfold μ
  rw [lintegral_pi_product_of_measurable (ginibreScaledWishartLaw (W n) (b n+k) k)
    (fun _ : Fin (L n) ↦ fun A : Matrix (Fin k) (Fin k) ℂ ↦ ENNReal.ofReal (A.det.re^p)) (fun _ ↦ hM),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, toReal_lintegral_ginibreScaledWishartLaw_center_det_pow (b n) k p (by omega)]

theorem tendsto_toReal_lintegral_crossoverCenterWishartDeterminantProduct_rank
    (k : ℕ) (b L : ℕ → ℕ) (hb : Tendsto b atTop atTop)
    {τ : ℝ} (hAspect : Tendsto (fun n ↦ (L n:ℝ)/((b n+k:ℕ):ℝ)) atTop (𝓝 τ)) :
    let W (n : ℕ) := ((b n+k:ℕ):ℝ)
    let μ (n : ℕ) := Measure.pi (fun _ : Fin (L n) ↦ ginibreScaledWishartLaw (W n) (b n+k) k)
    Tendsto (fun n ↦ (∫⁻ x, ∏ i, ENNReal.ofReal ((x i).det.re^k) ∂μ n).toReal) atTop (𝓝 1) := by
  simpa only [crossoverCenterWishartMomentDerivative_rank,mul_zero,Real.exp_zero] using
    tendsto_toReal_lintegral_crossoverCenterWishartDeterminantProduct k k b L hb hAspect

end NHBandPoisson
