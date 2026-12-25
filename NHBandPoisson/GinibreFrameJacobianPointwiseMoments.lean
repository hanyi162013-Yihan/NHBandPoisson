module

public import NHBandPoisson.GinibreFrameJacobianStability

/-! Pointwise likelihood expansions suitable for taking centered Gaussian expectations. -/

@[expose] public noncomputable section

namespace NHBandPoisson

theorem abs_exp_sub_one_sub_linear_le_quadratic (t : ℝ) :
    |Real.exp t-1-t|≤3*t^2*Real.exp |t| := by
  by_cases h : |t|≤1
  · refine (Real.abs_exp_sub_one_sub_id_le h).trans ?_
    have he : 1≤Real.exp |t| := Real.one_le_exp (abs_nonneg _)
    nlinarith only [he, mul_nonneg (sq_nonneg t) (sub_nonneg.mpr he),sq_nonneg t]
  · have ht : 1≤|t| := (lt_of_not_ge h).le
    have hSq : 1≤t^2 := by
      rw [← sq_abs]
      simpa only [one_pow] using pow_le_pow_left₀ zero_le_one ht 2
    have he : 1≤Real.exp |t| := Real.one_le_exp (abs_nonneg _)
    have htExp : |t|≤Real.exp |t| := by linarith [Real.add_one_le_exp |t|]
    have hTerm : Real.exp t≤Real.exp |t| := Real.exp_le_exp.mpr (le_abs_self t)
    calc
      _ ≤ |Real.exp t-1|+|t| := abs_sub _ _
      _ ≤ (Real.exp t+1)+|t| := by
        gcongr
        simpa only [abs_of_nonneg (Real.exp_nonneg _),abs_one] using abs_sub (Real.exp t) 1
      _ ≤ 3*Real.exp |t| := by linarith only [he,htExp,hTerm]
      _ ≤ _ := by
        have h' := mul_le_mul_of_nonneg_right hSq (Real.exp_nonneg |t|)
        nlinarith only [h']

theorem abs_exp_sub_one_le_linear (t : ℝ) :
    |Real.exp t-1|≤|t| *Real.exp |t| := by
  rcases le_or_gt 0 t with h|h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.one_le_exp h |> sub_nonneg.mpr)]
    have h' := Real.add_one_le_exp (-t)
    have hM := mul_le_mul_of_nonneg_right h' (Real.exp_nonneg t)
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hM
    nlinarith only [hM]
  · rw [abs_of_neg h,abs_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr h))]
    have h1 := Real.add_one_le_exp t
    have h2 := mul_le_mul_of_nonneg_left (Real.one_le_exp (neg_nonneg.mpr h.le)) (neg_nonneg.mpr h.le)
    linarith only [h1,h2]

variable {k n : ℕ}
local notation "I" => Fin k
local notation "J" => Fin (n+1)

def ginibreFrameRowJacobianLinear (u : J → I → ℝ) : ℝ :=
  -2*∑ j, ginibreFrameSiteMean (fun i ↦ u i j)

theorem ginibreFrameRowJacobian_pos (u : J → I → ℝ) : 0<ginibreFrameRowJacobian u := by
  unfold ginibreFrameRowJacobian
  apply inv_pos.mpr
  exact Finset.prod_pos fun j _ ↦ pow_pos
    (div_pos (Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty) (by positivity)) _

theorem abs_ginibreFrameRowJacobianLinear_le (u : J → I → ℝ) {a : ℝ}
    (ha : ∀ i j, |u i j|≤a) :
    |ginibreFrameRowJacobianLinear u|≤2*(k:ℝ)*a := by
  unfold ginibreFrameRowJacobianLinear
  rw [abs_mul,show |(-2:ℝ)|=2 by norm_num,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : I, a := Finset.sum_le_sum fun j _ ↦ by
      unfold ginibreFrameSiteMean
      rw [abs_div,abs_of_pos (by positivity : 0<(n+1:ℝ))]
      refine (div_le_iff₀ (by positivity : 0<(n+1:ℝ))).mpr ?_
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ha i j).trans_eq
        (by simp [nsmul_eq_mul]; ring))
    _ = _ := by simp [nsmul_eq_mul]

theorem abs_log_ginibreFrameRowJacobian_sub_linear_le_global (u : J → I → ℝ) {a : ℝ}
    (ha : 0≤a) (hu : ∀ i j, |u i j|≤a) :
    |Real.log (ginibreFrameRowJacobian u)-ginibreFrameRowJacobianLinear u|≤16*(k:ℝ)*a^2 := by
  by_cases h : a≤1/4
  · refine (abs_log_ginibreFrameRowJacobian_sub_linear_le u ha h hu).trans ?_
    gcongr
    norm_num
  · have hLog := abs_log_ginibreFrameRowJacobian_le u hu
    have hLin := abs_ginibreFrameRowJacobianLinear_le u hu
    have hk : 0≤(k:ℝ) := by positivity
    have hRest : (2*(k:ℝ)*a)+(2*(k:ℝ)*a)≤16*(k:ℝ)*a^2 := by
      nlinarith only [mul_nonneg (show (0:ℝ)≤a-1/4 by linarith) (mul_nonneg hk ha)]
    exact (abs_sub _ _).trans ((add_le_add hLog hLin).trans hRest)


theorem abs_exp_sub_one_sub_linear_of_log_bounds {t ℓ a b c : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hLog : |t|≤b*a) (hLinear : |t-ℓ|≤c*a^2) :
    |Real.exp t-1-ℓ|≤(3*b^2+c)*a^2*Real.exp (b*a) := by
  have hSq : t^2≤b^2*a^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hLog 2
    rwa [sq_abs,mul_pow] at h
  have hEx : Real.exp |t|≤Real.exp (b*a) := Real.exp_le_exp.mpr hLog
  have hEx₀ : 1≤Real.exp (b*a) := Real.one_le_exp (mul_nonneg hb ha)
  rw [show Real.exp t-1-ℓ=(Real.exp t-1-t)+(t-ℓ) by ring]
  have hTerm : 3*t^2*Real.exp |t|≤3*(b^2*a^2)*Real.exp (b*a) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hSq (by norm_num)) hEx
      (Real.exp_nonneg _) (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_exp_sub_one_sub_linear_le_quadratic t).trans hTerm) hLinear).trans ?_)
  calc
    _ ≤ 3*(b^2*a^2)*Real.exp (b*a)+(c*a^2)*Real.exp (b*a) :=
      add_le_add le_rfl (le_mul_of_one_le_right (mul_nonneg hc (sq_nonneg a)) hEx₀)
    _ = _ := by ring

theorem abs_ginibreFrameRowJacobian_sub_one_sub_linear_le (u : J → I → ℝ) {a : ℝ}
    (ha : 0≤a) (hu : ∀ i j, |u i j|≤a) :
    |ginibreFrameRowJacobian u-1-ginibreFrameRowJacobianLinear u|≤
      (12*(k:ℝ)^2+16*(k:ℝ))*a^2*Real.exp (2*(k:ℝ)*a) := by
  have h := abs_exp_sub_one_sub_linear_of_log_bounds ha
    (show 0≤2*(k:ℝ) by positivity) (show 0≤16*(k:ℝ) by positivity)
    (abs_log_ginibreFrameRowJacobian_le u hu)
    (abs_log_ginibreFrameRowJacobian_sub_linear_le_global u ha hu)
  rw [Real.exp_log (ginibreFrameRowJacobian_pos u)] at h
  exact h.trans_eq (by ring)

end NHBandPoisson
