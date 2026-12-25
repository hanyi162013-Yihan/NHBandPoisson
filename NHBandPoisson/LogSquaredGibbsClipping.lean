module

public import NHBandPoisson.GibbsScoreCubeSublinearVaryingSlopeRates

/-! Log-squared cutoffs still shrink the Gibbs clipping cube and
make its cubic comparison error tend to zero. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem eventually_gibbsIncrementRadius_clipping_of_logSquared
    {δ : ℝ} (hδ : 0 < δ) (ℓ : ℕ → ℕ) (hℓ : ∀ n, 1 ≤ ℓ n)
    (W L : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hL : ∀ n, 0 ≤ L n)
    (hWidth : Tendsto W atTop atTop) {B D J : ℝ} (_hB : 0 ≤ B) (hD : 0 ≤ D) (hJ : 0 ≤ J)
    (hSlope : ∀ᶠ n in atTop, (ℓ n:ℝ)*L n^2/W n ≤ B) :
    ∀ᶠ n in atTop, L n < W n/2 ∧ ∀ u : ℝ, 0 ≤ u → u ≤ D*(Real.log (W n))^2 →
      let r := gibbsIncrementRadius δ (W n) (L n) u
      let T := Real.sqrt (W n)*r
      2*r ≤ 1 ∧ J*T^3/W n ≤ 1 := by
  let s (n : ℕ) := Real.sqrt (W n)
  let x (n : ℕ) := Real.log (W n)
  let K := (1000/δ)*(2*Real.sqrt B+Real.sqrt (28*D))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hs (n : ℕ) : 0 < s n := Real.sqrt_pos.mpr (hW n)
  have hs₂ (n : ℕ) : s n^2 = W n := Real.sq_sqrt (hW n).le
  have hY : ∀ᶠ n in atTop, L n/s n ≤ Real.sqrt B := by
    filter_upwards [hSlope] with n hn
    apply Real.le_sqrt_of_sq_le
    rw [div_pow,hs₂]
    have hℓ' : (1:ℝ) ≤ ℓ n := by exact_mod_cast hℓ n
    exact (div_le_div_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _) hℓ') (hW n).le).trans hn
  have hLog : ∀ᶠ n in atTop, 1 ≤ x n := by
    filter_upwards [hWidth.eventually_ge_atTop (Real.exp 1)] with n hn
    exact Real.log_exp 1 ▸ Real.log_le_log (Real.exp_pos _) hn
  have hHalf : Tendsto (fun n ↦ x n/s n) atTop (𝓝 0) := by
    simpa only [x,s,Function.comp_def,Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp hWidth
  have hCube : Tendsto (fun n ↦ x n^3/W n) atTop (𝓝 0) := by
    simpa only [x,Function.comp_def,one_mul,add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp hWidth
  have hGap := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hWidth)).const_mul (Real.sqrt B)
  have hR := hHalf.const_mul (2*K)
  have hT := hCube.const_mul (J*K^3)
  simp only [mul_zero,Function.comp_apply] at hGap hR hT
  filter_upwards [hY,hLog,hGap.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    hR.eventually (Iio_mem_nhds zero_lt_one),hT.eventually (Iio_mem_nhds zero_lt_one)]
    with n hYn hXn hGn hRn hTn
  have hEq : s n*(L n/W n) = L n/s n := by
    rw [← hs₂]
    field_simp [(hs n).ne']
  have hBoundGap : L n/W n < 1/2 := by
    have hh : (L n/s n)*(s n)⁻¹ = L n/W n := by rw [← hs₂]; ring
    rw [← hh]
    exact (mul_le_mul_of_nonneg_right hYn (inv_nonneg.mpr (hs n).le)).trans_lt hGn
  refine ⟨(div_lt_iff₀ (hW n)).mp hBoundGap |>.trans_eq (by ring),?_⟩
  intro u hu hU r T
  have hr : 0 ≤ r := by dsimp [r,gibbsIncrementRadius]; positivity [hW n,hL n]
  have hTx : 0 ≤ T := mul_nonneg (hs n).le hr
  have hForm : T = (1000/δ)*(2*(L n/s n)+Real.sqrt (28*u)) := by
    have hSqrt : s n*Real.sqrt (28*u/W n) = Real.sqrt (28*u) := by
      unfold s
      rw [← Real.sqrt_mul (hW n).le]
      congr 1
      field_simp [(hW n).ne']
    unfold T r gibbsIncrementRadius
    change s n*(1000*(2*L n/W n+Real.sqrt (28*u/W n))/δ) = _
    rw [show s n*(1000*(2*L n/W n+Real.sqrt (28*u/W n))/δ) =
      (1000/δ)*(2*(s n*(L n/W n))+s n*Real.sqrt (28*u/W n)) by ring,hEq,hSqrt]
  have hx : 0 ≤ x n := zero_le_one.trans hXn
  have hU' : Real.sqrt (28*u) ≤ Real.sqrt (28*D)*x n := by
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hU (by norm_num))).trans_eq ?_
    rw [← mul_assoc,Real.sqrt_mul (by positivity : 0 ≤ 28*D),Real.sqrt_sq hx]
  have hTx' : T ≤ K*x n := by
    rw [hForm]
    unfold K
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [add_mul]
    exact add_le_add ((mul_le_mul_of_nonneg_left hYn (by norm_num)).trans
      (le_mul_of_one_le_right (by positivity) hXn)) hU'
  have hRt : r = T/s n := by
    change r = s n*r/s n
    field_simp [(hs n).ne']
  constructor
  · rw [hRt]
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hTx' (hs n).le)
      (by norm_num)).trans ?_
    exact (le_of_eq (by ring)).trans hRn.le
  · have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hTx hTx' 3) hJ) (hW n).le
    refine h.trans ?_
    calc
      J*(K*x n)^3/W n = J*K^3*(x n^3/W n) := by ring
      _ ≤ 1 := hTn.le

end NHBandPoisson
