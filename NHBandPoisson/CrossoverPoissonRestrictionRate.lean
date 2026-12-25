module

public import NHBandPoisson.CrossoverPoissonArcBalance

/-! The cutoff, shift, and trimming scales make the core error
smaller than the Poisson endpoint rate. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem eventually_crossoverPoissonRestrictionRate {c : ℝ} (hc : 0<c) :
    let A := 16/c
    ∀ᶠ T : ℝ in atTop, 3≤T ∧
      let q := ⌈1/((Real.log T/T^2)^(1/3:ℝ))⌉₊
      let r := A*Real.log T/T
      let Z := Real.exp (-c*T*r)+(T^16)⁻¹
      0<r ∧ 4*r<1/(q:ℝ) ∧
      (q:ℝ)*(((q:ℝ)+1)*(1+T^10)*(1+Real.log (T^12))*Z+1/T^12+r+Z) ≤
        (2*A+400)*crossoverPoissonEndpointRate T := by
  intro A
  have hA : 0<A := by unfold A; positivity
  have hSmall := (tendsto_crossoverPoissonEndpointRate.const_mul (2*A+3)).eventually_lt_const
    (show (2*A+3)*0<1/4 by norm_num)
  filter_upwards [eventually_ge_atTop (3:ℝ),hSmall] with T hT hSmallT
  refine ⟨hT,?_⟩
  intro q r Z
  have hT₀ : 0<T := by linarith
  have hT₁ : 1≤T := by linarith
  have hLog₀ : 0<Real.log T := Real.log_pos (by linarith)
  have hLog : Real.log T≤T := (Real.log_le_sub_one_of_pos hT₀).trans (by linarith)
  have hr : 0<r := by unfold r; positivity
  obtain ⟨hq,hBal⟩ := crossoverPoissonArcBalance hT hA.le
  have hq' : 0<(q:ℝ) := by exact_mod_cast hq
  have hQ : (q:ℝ)≤2*T := crossoverPoissonArcChoice_card_le hT
  have hLead : (q:ℝ)*r+T⁻¹≤(2*A+3)*crossoverPoissonEndpointRate T := by
    refine (show (q:ℝ)*r+T⁻¹ ≤ (q:ℝ)*r+1/(q:ℝ)+T*(1/(q:ℝ))^2+T⁻¹ by
      linarith only [show 0≤1/(q:ℝ) by positivity,show 0≤T*(1/(q:ℝ))^2 by positivity]).trans hBal
  have hFit : 4*r<1/(q:ℝ) := (lt_div_iff₀ hq').mpr (by
    have h := hLead.trans_lt hSmallT
    nlinarith only [h,inv_nonneg.mpr hT₀.le])
  refine ⟨hr,hFit,?_⟩
  have hRate : T⁻¹≤crossoverPoissonEndpointRate T := by
    let b := (Real.log T/T^2)^(1/3:ℝ)
    have hb : 0<b := by unfold b; positivity
    have hb₃ : b^3=Real.log T/T^2 := by
      unfold b
      rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity),
        show (1/3:ℝ)*((3:ℕ):ℝ)=1 by norm_num,Real.rpow_one]
    have hLb : 1≤Real.log T := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos _) (Real.exp_one_lt_three.le.trans hT)
    have hTb : 1≤T*b := by
      apply (pow_le_pow_iff_left₀ (by norm_num : 0≤(1:ℝ)) (by positivity) (by decide : (3:ℕ)≠0)).mp
      rw [one_pow,mul_pow,hb₃,← mul_div_assoc]
      have he : T^3*Real.log T/T^2=T*Real.log T := by field_simp
      rw [he]
      exact one_le_mul_of_one_le_of_one_le hT₁ hLb
    change T⁻¹≤T*b^2
    rw [← one_div]
    apply (div_le_iff₀ hT₀).mpr
    have h := pow_le_pow_left₀ (by norm_num : 0≤(1:ℝ)) hTb 2
    rw [one_pow] at h
    convert h using 1 <;> ring
  have hZ : Z=2*(T^16)⁻¹ := by
    have he : -c*T*r=-(16*Real.log T) := by
      unfold r A
      field_simp
    unfold Z
    rw [he,Real.exp_neg,show (16:ℝ)=((16:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log hT₀]
    ring
  have hQ' : (q:ℝ)+1≤3*T := by linarith
  have hShift : 1+T^10≤2*T^10 := by
    have h := one_le_pow₀ hT₁ (n:=10)
    linarith
  have hCut : 1+Real.log (T^12)≤13*T := by
    rw [Real.log_pow]
    norm_num
    linarith
  have hCut₀ : 0≤1+Real.log (T^12) := by
    have h := Real.log_nonneg (one_le_pow₀ hT₁ (n:=12))
    linarith
  have hMain : (q:ℝ)*(((q:ℝ)+1)*(1+T^10)*(1+Real.log (T^12))*Z)≤312*T⁻¹ := by
    have hZ₀ : 0≤Z := by rw [hZ]; positivity
    calc
      _ ≤ (2*T)*(3*T*(2*T^10)*(13*T)*Z) := by gcongr
      _ = 312*(T^2)⁻¹*T⁻¹ := by
        rw [hZ]
        field_simp
        <;> ring
      _ ≤ _ := by
        have hInv : (T^2)⁻¹≤1 := inv_le_one_of_one_le₀ (one_le_pow₀ hT₁ (n:=2))
        have h := mul_le_mul_of_nonneg_left hInv (by norm_num : 0≤(312:ℝ))
        exact mul_le_mul_of_nonneg_right (by simpa only [mul_one] using h) (inv_nonneg.mpr hT₀.le)
  have hInvPow (j : ℕ) (hj : 2≤j) : (T^j)⁻¹≤(T^2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hT₁ hj)
  have hQt : (q:ℝ)*(T^2)⁻¹≤2*T⁻¹ := by
    refine (mul_le_mul_of_nonneg_right hQ (by positivity)).trans_eq ?_
    field_simp
  have hJ : (q:ℝ)*(T^12)⁻¹≤2*T⁻¹ := by
    exact (mul_le_mul_of_nonneg_left (hInvPow 12 (by decide)) (by positivity)).trans hQt
  have hF : (q:ℝ)*Z≤4*T⁻¹ := by
    rw [hZ]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hInvPow 16 (by decide))
      (by norm_num : 0≤(2:ℝ))) (by positivity)).trans ?_
    nlinarith only [hQt]
  have hRate₀ : 0≤crossoverPoissonEndpointRate T := (inv_nonneg.mpr hT₀.le).trans hRate
  rw [div_eq_mul_inv (a:=(1:ℝ)),one_mul]
  simp only [mul_add]
  linarith only [hLead,hMain,hJ,hF,hRate,hRate₀]

end NHBandPoisson
