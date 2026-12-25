module

public import NHBandPoisson.CrossoverArcShortArcSeries

/-! The alternating simplex coefficients give the hyperbolic-sine
majorant used for the large-radius spectral averaging estimate. -/

@[expose] public noncomputable section

namespace NHBandPoisson

def crossoverArcNormalizedSinh (x : ℝ) : ℝ := ∑' m : ℕ,x^(2*m)/((2*m+1).factorial:ℝ)

theorem crossoverArcNormalizedSinh_eq {x : ℝ} (hx : x≠0) :
    crossoverArcNormalizedSinh x=Real.sinh x/x := by
  unfold crossoverArcNormalizedSinh
  rw [Real.sinh_eq_tsum,← tsum_div_const]
  apply tsum_congr
  intro m
  rw [pow_succ]
  field_simp [hx]

theorem crossoverArcNormalizedSinh_zero : crossoverArcNormalizedSinh 0=1 := by
  unfold crossoverArcNormalizedSinh
  rw [tsum_eq_single 0]
  · norm_num
  · intro m hm
    rw [zero_pow (by omega : 2*m≠0),zero_div]

private theorem crossoverArcNormalizedSinh_summable_and_le {x : ℝ} (hx : 0≤x) :
    Summable (fun m : ℕ ↦ x^(2*m)/((2*m+1).factorial:ℝ)) ∧
      crossoverArcNormalizedSinh x≤Real.exp x := by
  have hM (m : ℕ) : x^(2*m)/((2*m+1).factorial:ℝ)≤x^(2*m)/((2*m).factorial:ℝ) :=
    div_le_div_of_nonneg_left (pow_nonneg hx _) (by positivity)
      (by exact_mod_cast Nat.factorial_le (Nat.le_succ (2*m)))
  have hC := Real.hasSum_cosh x
  have hS : Summable (fun m : ℕ ↦ x^(2*m)/((2*m+1).factorial:ℝ)) :=
    .of_nonneg_of_le (fun _ ↦ by positivity) hM hC.summable
  refine ⟨hS,(hS.tsum_le_tsum hM hC.summable).trans ?_⟩
  rw [hC.tsum_eq,Real.cosh_eq]
  have h := Real.exp_le_exp.mpr (neg_le_self hx)
  linarith

theorem crossoverArcShortArcSecondMoment_div_le_sinh {k : ℝ→ℝ} (hk : Continuous k)
    (hk₀ : ∀ x,0≤k x) (hkP : Function.Periodic k 1) (hkM : (∫ x in (0:ℝ)..1,k x)=1)
    {d T y : ℝ} (hd : 0<d) (hd₁ : d≤1) (hT : 0≤T) (hy : 0≤y) :
    crossoverArcShortArcSecondMoment k T d y/d≤
      Real.exp (d*y)*crossoverArcNormalizedSinh (d*Real.sqrt (T*y)) := by
  let a := crossoverArcShortArcCoefficient k d
  let x := T*y
  let z := d*Real.sqrt x
  have hx : 0≤x := mul_nonneg hT hy
  have hz : 0≤z := mul_nonneg hd.le (Real.sqrt_nonneg _)
  have hZ : z^2=x*d^2 := by unfold z; rw [mul_pow,Real.sq_sqrt hx,mul_comm]
  have hA := crossoverArcShortArcCoefficient_bounds hk hk₀ hkP hkM hd.le hd₁
  have hM (m : ℕ) : x^m*a m≤d*(z^(2*m)/((2*m+1).factorial:ℝ)) := by
    calc
      _ ≤ x^m*(d^(2*m+1)/((2*m+1).factorial:ℝ)) :=
        mul_le_mul_of_nonneg_left (hA m).2 (pow_nonneg hx _)
      _ = _ := by
        rw [pow_mul z,hZ,pow_add d (2*m) 1,pow_one,mul_pow x (d^2),← pow_mul d]
        ring
  have hS := (crossoverArcNormalizedSinh_summable_and_le hz).1.mul_left d
  have hX : Summable (fun m ↦ x^m*a m) :=
    .of_nonneg_of_le (fun m ↦ mul_nonneg (pow_nonneg hx _) (hA m).1) hM hS
  have hSum : (∑' m,x^m*a m)≤d*crossoverArcNormalizedSinh z := by
    rw [crossoverArcNormalizedSinh,← tsum_mul_left]
    exact hX.tsum_le_tsum hM hS
  apply (div_le_iff₀ hd).mpr
  change Real.exp (d*y)*(∑' m,x^m*a m)≤Real.exp (d*y)*crossoverArcNormalizedSinh z*d
  exact (mul_le_mul_of_nonneg_left hSum (Real.exp_nonneg _)).trans_eq (by ring)

theorem crossoverArcShortArcSecondMoment_log_le_linear {k : ℝ→ℝ} (hk : Continuous k)
    (hk₀ : ∀ x,0≤k x) (hkP : Function.Periodic k 1) (hkM : (∫ x in (0:ℝ)..1,k x)=1)
    {d T y : ℝ} (hd : 0<d) (hd₁ : d≤1) (hT : 0≤T) (hy : 0≤y) :
    Real.log (crossoverArcShortArcSecondMoment k T d y/d)≤d*y+d*Real.sqrt (T*y) := by
  have hPos := (crossoverArcShortArcSecondMoment_bounds hk hk₀ hkP hkM hd hd₁ hT hy).1
  apply (Real.log_le_iff_le_exp (div_pos hPos hd)).mpr
  rw [Real.exp_add]
  refine (crossoverArcShortArcSecondMoment_div_le_sinh hk hk₀ hkP hkM hd hd₁ hT hy).trans ?_
  exact mul_le_mul_of_nonneg_left (crossoverArcNormalizedSinh_summable_and_le
    (mul_nonneg hd.le (Real.sqrt_nonneg _))).2 (Real.exp_nonneg _)

end NHBandPoisson
