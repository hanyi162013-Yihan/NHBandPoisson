module

public import NHBandPoisson.CrossoverRankOneRadialMoments
public import NHBandPoisson.KernelStirlingBounds

/-! The exponential-series remainder on a regular scalar angular
chart is uniform even when the bulk source is zero. -/

@[expose] public noncomputable section

open NormedSpace
open scoped BigOperators

namespace NHBandPoisson

theorem norm_crossoverTruncatedExp_remainder (n : ℕ) (z : ℂ) {d : ℝ}
    (hd : 0≤d) (hd' : d<1) (hz : ‖z‖≤d*(n+1:ℝ)) :
    ‖Complex.exp z-crossoverTruncatedExp n z‖≤
      ‖z‖^(n+1)/((n+1).factorial:ℝ)/(1-d) := by
  let k := n+1
  let f (i : ℕ) := z^i/(i.factorial:ℂ)
  have hf' : f=fun i ↦ ((i.factorial:ℂ)⁻¹) • z^i := by
    funext i
    unfold f
    rw [smul_eq_mul,div_eq_mul_inv,mul_comm]
  have hSeries : HasSum f (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    simpa only [hf'] using exp_series_hasSum_exp' (𝕂:=ℂ) z
  have hNorm : Summable (fun i ↦ ‖f i‖) := by
    simpa only [hf'] using norm_expSeries_summable' (𝕂:=ℂ) z
  have hTail : Summable (fun i ↦ ‖f (i+k)‖) := (summable_nat_add_iff k).mpr hNorm
  have hR : Complex.exp z-crossoverTruncatedExp n z=∑' i, f (i+k) := by
    rw [← hSeries.tsum_eq,← hSeries.summable.sum_add_tsum_nat_add k]
    change _-(∑ i ∈ Finset.range k, f i)=_
    exact add_sub_cancel_left _ _
  let M (i : ℕ) := ‖z‖^i/(i.factorial:ℝ)
  have hF (i : ℕ) : ‖f i‖=M i := by
    rw [show f i=z^i/((i.factorial:ℕ):ℂ) from rfl,norm_div,norm_pow,Complex.norm_natCast]
  have hRec (i : ℕ) : M (i+k+1)≤d*M (i+k) := by
    have hI : 0<(i+k+1:ℕ) := by omega
    have hI' : 0<((i+k+1:ℕ):ℝ) := by exact_mod_cast hI
    have hK : (n+1:ℝ)≤((i+k+1:ℕ):ℝ) := by
      exact_mod_cast (show n+1 ≤ i+k+1 by unfold k; omega)
    have hDiv : ‖z‖/((i+k+1:ℕ):ℝ)≤d :=
      (div_le_iff₀ hI').mpr (hz.trans (mul_le_mul_of_nonneg_left hK hd))
    have hEq : M (i+k+1)=(‖z‖/((i+k+1:ℕ):ℝ))*M (i+k) := by
      unfold M
      rw [pow_succ,Nat.factorial_succ,Nat.cast_mul]
      field_simp
    rw [hEq]
    exact mul_le_mul_of_nonneg_right hDiv (by unfold M; positivity)
  have hEach (i : ℕ) : M (i+k)≤M k*d^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show i+1+k = i+k+1 by omega]
      exact (hRec i).trans ((mul_le_mul_of_nonneg_left ih hd).trans_eq (by rw [pow_succ]; ring))
  have hGeo : Summable (fun i : ℕ ↦ M k*d^i) := (summable_geometric_of_lt_one hd hd').mul_left _
  rw [hR]
  refine (norm_tsum_le_tsum_norm hTail).trans ((hTail.tsum_le_tsum (fun i ↦ (hF _).trans_le (hEach i)) hGeo).trans_eq ?_)
  rw [tsum_mul_left,tsum_geometric_of_lt_one hd hd',← div_eq_mul_inv]

theorem norm_crossoverTruncatedExp_relative_error (n : ℕ) (z : ℂ) {d r : ℝ}
    (hd : 0≤d) (hd' : d<1) (hz : ‖z‖≤d*(n+1:ℝ))
    (hr : ‖z‖/(n+1:ℝ)*Real.exp (1-z.re/(n+1:ℝ))≤r) :
    ‖crossoverTruncatedExp n z/(Complex.exp z)-1‖≤r^(n+1)/(1-d) := by
  let W := (n+1:ℝ)
  have hW : 0<W := by unfold W; positivity
  have hRel : ‖crossoverTruncatedExp n z/(Complex.exp z)-1‖=
      ‖Complex.exp z-crossoverTruncatedExp n z‖/Real.exp z.re := by
    rw [← div_self (Complex.exp_ne_zero z),← sub_div,norm_div,norm_sub_rev,Complex.norm_exp]
  have hFac : 0<(W/Real.exp 1)^(n+1) := by positivity
  have hBase : (W/Real.exp 1)^(n+1)≤((n+1).factorial:ℝ) := by
    simpa only [W,Nat.cast_add,Nat.cast_one] using factorial_ge_expBase (n+1)
  rw [hRel]
  calc
    _ ≤ (‖z‖^(n+1)/((n+1).factorial:ℝ)/(1-d))/Real.exp z.re :=
      div_le_div_of_nonneg_right (norm_crossoverTruncatedExp_remainder n z hd hd' hz) (Real.exp_nonneg _)
    _ ≤ (‖z‖^(n+1)/(W/Real.exp 1)^(n+1)/(1-d))/Real.exp z.re := by
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) hFac hBase) (sub_nonneg.mpr hd'.le)) (Real.exp_nonneg _)
    _ = (‖z‖/W*Real.exp (1-z.re/W))^(n+1)/(1-d) := by
      have hExpPow : Real.exp W=(Real.exp 1)^(n+1) := by
        rw [← Real.exp_nat_mul,mul_one]
        push_cast
        rfl
      rw [mul_pow,← Real.exp_nat_mul,
        show ((n+1:ℕ):ℝ)*(1-z.re/W)=W-z.re by push_cast; unfold W; field_simp,
        Real.exp_sub,hExpPow]
      simp only [div_pow,mul_pow,div_div_eq_mul_div]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr _) (sub_nonneg.mpr hd'.le)

end NHBandPoisson
