module

public import NHBandPoisson.GrowingDensityBetaResponse

/-! Integration by parts for the tilted Beta moments in the growing-width
Poisson density calculation. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Interval

namespace NHBandPoisson

private def growingDensityBetaMomentIntegrand (n a : ℕ) (t u : ℝ) : ℝ :=
  growingDensityPinBeta n u*u^a*Real.exp (((n:ℝ)+2)*t*u)

private theorem continuous_growingDensityBetaMomentIntegrand (n a : ℕ) (t : ℝ) :
    Continuous (growingDensityBetaMomentIntegrand n a t) := by
  unfold growingDensityBetaMomentIntegrand growingDensityPinBeta
  fun_prop

/-- An exact recurrence, including the boundary contribution at zero for
the zeroth moment. -/
theorem growingDensityPinBetaMoment_recurrence (n a : ℕ) (t : ℝ) :
    ((n:ℝ)+1+a-((n:ℝ)+2)*t)*growingDensityPinBetaMoment n a t =
      (a:ℝ)*growingDensityPinBetaMoment n (a-1) t -
        ((n:ℝ)+2)*t*growingDensityPinBetaMoment n (a+1) t +
        (if a=0 then (n:ℝ)+1 else 0) := by
  let w : ℝ := (n:ℝ)+2
  let b : ℝ := (n:ℝ)+1
  let L (k : ℕ) := growingDensityBetaMomentIntegrand n k t
  let F (u : ℝ) := b*((1-u)^(n+1)*u^a*Real.exp (w*t*u))
  let D (u : ℝ) := -b*L a u+(a:ℝ)*(L (a-1) u-L a u)+w*t*(L a u-L (a+1) u)
  have ha (u : ℝ) : (a:ℝ)*u^(a-1)*u=(a:ℝ)*u^a := by
    cases a with
    | zero => simp
    | succ a => simp [pow_succ, mul_assoc]
  have hDiff (u : ℝ) : HasDerivAt F (D u) u := by
    have hLeft := ((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)).pow (n+1)
    have hRight := (hasDerivAt_id u).pow a
    have hExp := (((hasDerivAt_id u).const_mul (w*t)).exp)
    convert (((hLeft.mul hRight).mul hExp).const_mul b) using 1
    · funext v
      unfold F
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, id_eq]
    · dsimp only [D, L, growingDensityBetaMomentIntegrand, growingDensityPinBeta, b, w]
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, id_eq, zero_sub, Nat.cast_add,
        Nat.cast_one, add_tsub_cancel_right, pow_succ (1-u) n, pow_succ u a, neg_mul, mul_one]
      linear_combination
        (((n:ℝ)+1)*(1-u)^n*Real.exp (((n:ℝ)+2)*t*u)) * (ha u)
  have hCont (k : ℕ) : Continuous (L k) := continuous_growingDensityBetaMomentIntegrand n k t
  have hDC : Continuous D := (((hCont a).const_mul (-b)).add
    (((hCont (a-1)).sub (hCont a)).const_mul a)).add
      (((hCont a).sub (hCont (a+1))).const_mul (w*t))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hDiff u)
    (hDC.intervalIntegrable 0 1)
  have hEnd : F 1-F 0 = -(if a=0 then (n:ℝ)+1 else 0) := by
    cases a <;> simp [F, b, zero_pow]
  rw [hEnd] at hFTC
  have hI (k : ℕ) : IntervalIntegrable (L k) volume 0 1 := (hCont k).intervalIntegrable 0 1
  change (∫ u in (0:ℝ)..1,
    (-b*L a u+(a:ℝ)*(L (a-1) u-L a u))+w*t*(L a u-L (a+1) u)) = _ at hFTC
  have hDL := ((hI a).const_mul (-b)).add (((hI (a-1)).sub (hI a)).const_mul (a:ℝ))
  have hDR := ((hI a).sub (hI (a+1))).const_mul (w*t)
  rw [intervalIntegral.integral_add hDL hDR,
    intervalIntegral.integral_add ((hI a).const_mul _) (((hI (a-1)).sub (hI a)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hI (a-1)) (hI a), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hI a) (hI (a+1))] at hFTC
  change -b*growingDensityPinBetaMoment n a t+
    (a:ℝ)*(growingDensityPinBetaMoment n (a-1) t-growingDensityPinBetaMoment n a t)+
      w*t*(growingDensityPinBetaMoment n a t-growingDensityPinBetaMoment n (a+1) t) = _ at hFTC
  dsimp only [b, w] at hFTC
  linarith only [hFTC]

theorem growingDensityPinBetaMoment_nonneg (n a : ℕ) (t : ℝ) :
    0 ≤ growingDensityPinBetaMoment n a t := by
  apply intervalIntegral.integral_nonneg zero_le_one
  intro u hu
  unfold growingDensityPinBeta
  positivity [hu.1, sub_nonneg.mpr hu.2]

/-- The moments in the rescaled coordinate `x = W*u`. -/
def growingDensityScaledBetaMoment (n a : ℕ) (t : ℝ) : ℝ :=
  ((n:ℝ)+2)^a*growingDensityPinBetaMoment n a t

@[simp] theorem growingDensityScaledBetaMoment_zero (n : ℕ) (t : ℝ) :
    growingDensityScaledBetaMoment n 0 t = growingDensityPinBetaMoment n 0 t := by
  simp [growingDensityScaledBetaMoment]

theorem growingDensityScaledBetaMoment_nonneg (n a : ℕ) (t : ℝ) :
    0 ≤ growingDensityScaledBetaMoment n a t :=
  mul_nonneg (by positivity) (growingDensityPinBetaMoment_nonneg n a t)

theorem growingDensityScaledBetaMoment_zero_recurrence (n : ℕ) (t : ℝ) :
    (1-t-1/((n:ℝ)+2))*growingDensityScaledBetaMoment n 0 t =
      1-1/((n:ℝ)+2)-t*growingDensityScaledBetaMoment n 1 t/((n:ℝ)+2) := by
  have h := growingDensityPinBetaMoment_recurrence n 0 t
  norm_num at h
  have hw : (n:ℝ)+2 ≠ 0 := by positivity
  simp only [growingDensityScaledBetaMoment, pow_zero, pow_one, one_mul]
  field_simp [hw]
  linear_combination h

theorem growingDensityScaledBetaMoment_succ_recurrence (n a : ℕ) (t : ℝ) :
    (1-t+(a:ℝ)/((n:ℝ)+2))*growingDensityScaledBetaMoment n (a+1) t =
      ((a:ℝ)+1)*growingDensityScaledBetaMoment n a t -
        t*growingDensityScaledBetaMoment n (a+2) t/((n:ℝ)+2) := by
  have h := growingDensityPinBetaMoment_recurrence n (a+1) t
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.succ_ne_zero, ite_false, add_zero,
    show a+1+1=a+2 by omega] at h
  have hw : (n:ℝ)+2 ≠ 0 := by positivity
  unfold growingDensityScaledBetaMoment
  rw [pow_succ _ a, pow_add _ a 2]
  field_simp [hw]
  linear_combination h

end NHBandPoisson
