module

public import NHBandPoisson.RealPolynomialWeightedMoments
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Order.Interval.Set.Infinite

/-! The limiting scaled bridge-variance functional is the polynomial
moment of a positive density after a square change of variable. -/

@[expose] public noncomputable section

open Function MeasureTheory Polynomial Set
open scoped Interval

namespace NHBandPoisson

private theorem continuous_bridgeVarianceMomentIntegrand (a : ℝ) (p : ℝ[X]) :
    Continuous (fun t : ℝ ↦ a^2*t^2*p.eval (a*t^2)) := by
  have h : Continuous (fun t : ℝ ↦ a*t^2) := continuous_const.mul (continuous_id.pow 2)
  exact (continuous_const.mul (continuous_id.pow 2)).mul (p.continuous.comp h)

def bridgeVarianceLimitPolynomialMoment (a : ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ t in (0:ℝ)..1, a^2*t^2*p.eval (a*t^2)
  map_add' p q := by
    change (∫ t in (0:ℝ)..1, a^2*t^2*(p+q).eval (a*t^2)) =
      (∫ t in (0:ℝ)..1, a^2*t^2*p.eval (a*t^2)) + (∫ t in (0:ℝ)..1, a^2*t^2*q.eval (a*t^2))
    simp_rw [eval_add,mul_add]
    exact intervalIntegral.integral_add ((continuous_bridgeVarianceMomentIntegrand a p).intervalIntegrable 0 1)
      ((continuous_bridgeVarianceMomentIntegrand a q).intervalIntegrable 0 1)
  map_smul' c p := by
    change (∫ t in (0:ℝ)..1, a^2*t^2*(c • p).eval (a*t^2)) = c*(∫ t in (0:ℝ)..1, a^2*t^2*p.eval (a*t^2))
    simp_rw [eval_smul,smul_eq_mul,mul_left_comm (a^2*_) c,intervalIntegral.integral_const_mul]

theorem bridgeVarianceLimitPolynomialMoment_X_pow (a : ℝ) (j : ℕ) :
    bridgeVarianceLimitPolynomialMoment a (X^j) = a^(j+2)/((2*j+3:ℕ):ℝ) := by
  change (∫ t in (0:ℝ)..1, a^2*t^2*(X^j : ℝ[X]).eval (a*t^2)) = _
  simp_rw [eval_pow,eval_X]
  have h (t : ℝ) : a^2*t^2*(a*t^2)^j = a^(j+2)*t^(2*j+2) := by
    rw [mul_pow,← pow_mul,pow_add a j 2,pow_add t (2*j) 2]
    ring
  simp_rw [h,intervalIntegral.integral_const_mul]
  rw [integral_pow]
  simp only [one_pow,zero_pow (by omega : (2*j+2+1:ℕ) ≠ 0),sub_zero,mul_one_div]
  congr 1
  push_cast
  ring

theorem bridgeVarianceLimitPolynomialMoment_mul_self_pos {a : ℝ} (ha : 0 < a)
    {p : ℝ[X]} (hp : p ≠ 0) :
    0 < bridgeVarianceLimitPolynomialMoment a (p*p) := by
  let F (t : ℝ) := a^2*t^2*(p*p).eval (a*t^2)
  have hC : Continuous F := continuous_bridgeVarianceMomentIntegrand a (p*p)
  have h₀ (t : ℝ) : 0 ≤ F t := by
    unfold F
    rw [eval_mul,← pow_two]
    positivity
  have hSome : ∃ x ∈ Ioo (0:ℝ) a, p.eval x ≠ 0 := by
    by_contra! h
    exact (Set.Ioo_infinite ha) ((finite_setOfPred_isRoot hp).subset fun x hx ↦ h x hx)
  obtain ⟨x,hx,hpX⟩ := hSome
  let t := Real.sqrt (x/a)
  have hxa : 0 < x/a := div_pos hx.1 ha
  have ht₀ : 0 < t := Real.sqrt_pos.mpr hxa
  have ht₁ : t < 1 := by
    change Real.sqrt (x/a) < 1
    rw [← Real.sqrt_one,Real.sqrt_lt_sqrt_iff hxa.le]
    exact (div_lt_one ha).mpr hx.2
  have hxt : a*t^2 = x := by
    unfold t
    rw [Real.sq_sqrt hxa.le,mul_div_cancel₀ _ ha.ne']
  have hF : 0 < F t := by
    unfold F
    rw [hxt,eval_mul,← pow_two]
    exact mul_pos (mul_pos (pow_pos ha _) (pow_pos ht₀ _)) (sq_pos_of_ne_zero hpX)
  have hOpen : IsOpen (support F ∩ Ioo (0:ℝ) 1) :=
    hC.isOpen_support.inter isOpen_Ioo
  have hNonempty : (support F ∩ Ioo (0:ℝ) 1).Nonempty := ⟨t,hF.ne',ht₀,ht₁⟩
  have hμ := IsOpen.measure_pos (volume : Measure ℝ) hOpen hNonempty
  change 0 < ∫ t in (0:ℝ)..1, F t
  apply (intervalIntegral.integral_pos_iff_support_of_nonneg_ae (ae_of_all _ h₀)
    (hC.intervalIntegrable 0 1)).mpr
  exact ⟨zero_lt_one,hμ.trans_le (measure_mono (inter_subset_inter_right _ Ioo_subset_Ioc_self))⟩

end NHBandPoisson
