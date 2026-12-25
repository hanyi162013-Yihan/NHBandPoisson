module

public import NHBandPoisson.KernelNormalizedBadCount

/-! The cost of atypical rows is sublinear in the path length at large width. -/

@[expose] public section

open scoped BigOperators Topology
open Filter

namespace NHBandPoisson

noncomputable def kernelTableLogConstant (δ D : ℝ) : ℝ :=
  5*D+11+2*Real.log 3+2*Real.log 2+|Real.log (δ/2)|+|Real.log (δ/6)|

theorem kernelTableEnvelope_logRatio_le (W n : ℕ) (δ D : ℝ) (hδ : 0 < δ) :
    Real.log (kernelTableEnvelopeUpper W n D / kernelBalancedNormalizerLower W n δ D)
      + ((n+1 : ℕ) : ℝ)*Real.log 2 ≤
      ((n+1 : ℕ) : ℝ)*(kernelTableLogConstant δ D+5*Real.log ((W : ℝ)+1))+2*(W : ℝ)*Real.log 3 := by
  have hU : Real.log (kernelTableEnvelopeUpper W n D) =
      (n : ℝ)*Real.log 2+((n+1 : ℕ) : ℝ)*(2*D+Real.log (1+3*(W : ℝ))) := by
    unfold kernelTableEnvelopeUpper
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
      Real.log_mul (by positivity) (by positivity),Real.log_exp]
  have hL : Real.log (kernelBalancedNormalizerLower W n δ D) =
      ((n+1 : ℕ) : ℝ)*(-11-4*Real.log ((W : ℝ)+1))-2*(W : ℝ)*Real.log 3+
        Real.log (δ/2)+(n : ℝ)*Real.log (δ/6)+((n+1 : ℕ) : ℝ)*(-3*D-Real.log 3) := by
    unfold kernelBalancedNormalizerLower
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow,Real.log_div (by positivity : Real.exp (-11 : ℝ) ≠ 0)
      (by positivity : ((W : ℝ)+1)^4 ≠ 0),
      Real.log_div (by positivity : Real.exp (-3*D) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0),
      Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0),
      Real.log_one,Real.log_exp,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have hLog : Real.log (1+3*(W : ℝ))≤Real.log 3+Real.log ((W : ℝ)+1) := by
    rw [← Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by positivity : (W : ℝ)+1 ≠ 0)]
    exact Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_div (kernelTableEnvelopeUpper_pos W n D).ne'
    (kernelBalancedNormalizerLower_pos W n δ D hδ).ne',hU,hL]
  unfold kernelTableLogConstant
  have hN : (0 : ℝ)≤n := by positivity
  have hNN : (n : ℝ)≤((n+1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hOne : (1 : ℝ)≤((n+1 : ℕ) : ℝ) := by exact_mod_cast (show 1≤n+1 by omega)
  have hS : (0 : ℝ)≤((n+1 : ℕ) : ℝ) := by positivity
  have hA : -Real.log (δ/2) ≤ ((n+1 : ℕ) : ℝ)*|Real.log (δ/2)| := by
    exact (neg_le_abs _).trans (le_mul_of_one_le_left (abs_nonneg _) hOne)
  have hB : -(n : ℝ)*Real.log (δ/6) ≤ ((n+1 : ℕ) : ℝ)*|Real.log (δ/6)| := by
    calc
      _ = (n : ℝ)*(-Real.log (δ/6)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (neg_le_abs _) hN).trans
        (mul_le_mul_of_nonneg_right hNN (abs_nonneg _))
  have hC := mul_le_mul_of_nonneg_right hNN (Real.log_nonneg (by norm_num : (1 : ℝ)≤2))
  have hE := mul_le_mul_of_nonneg_left hLog hS
  linarith only [hA,hB,hC,hE]

theorem kernelTableLogCoefficient_eventually_small (δ D η τ : ℝ) (hτ : 0 < τ) :
    ∀ᶠ W : ℕ in atTop,
      (kernelTableLogConstant δ D+5*Real.log ((W : ℝ)+1))/((W : ℝ)*η^2/32) ≤ τ := by
  have hLog : Tendsto (fun W : ℕ ↦ Real.log ((W : ℝ)+1)/(W : ℝ)) atTop (𝓝 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
    have hW : Tendsto (fun W : ℕ ↦ (W : ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    convert h.comp hW using 1
    funext W
    have hi : 1*((W : ℝ)+1)+(-1) = W := by ring
    simp only [Function.comp_apply,pow_one,hi]
  have hConst : Tendsto (fun W : ℕ ↦ kernelTableLogConstant δ D/(W : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hScale := ((hConst.add (hLog.const_mul 5)).const_mul (32/η^2))
  have hTarget : Tendsto
      (fun W : ℕ ↦ (kernelTableLogConstant δ D+5*Real.log ((W : ℝ)+1))/((W : ℝ)*η^2/32))
      atTop (𝓝 0) := by
    convert hScale using 1
    · funext W
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
      ring
    · simp
  exact (hTarget.eventually (Iio_mem_nhds hτ)).mono (fun W h ↦ le_of_lt h)

/-- For each fixed bulk gap, profile bound, and row tolerance, the mean
number of bad rows has an arbitrary small linear coefficient at large width. -/
theorem kernelNormalizedTable_expectedBad_eventually_le (δ D η τ : ℝ)
    (hδ : 0 < δ) (hD : 0 ≤ D) (hη : 0 < η) (hη' : η≤2) (hτ : 0 < τ) :
    ∃ W₀ : ℕ, ∀ k ≥ W₀, ∀ (n : ℕ) (hk : 0 < k) (z : ℂ) (_hz : ‖z‖^2≤1-δ)
      (y : Fin n → ℝ), (∀ i, |y i|≤D) → ∀ θ : ℝ, 0 ≤ θ → θ≤1 →
      (∑ x ∈ kernelFeasibleTables (k+1) n, kernelNormalizedTableWeight k hk z y θ x *
        kernelReferenceTableBadCount (k+1) (‖z‖^2) η x) ≤
        64*Real.log 3/η^2+τ*((n+1 : ℕ) : ℝ) := by
  have hW₁ : ∀ᶠ W : ℕ in atTop, 6 ≤ δ*(W : ℝ) :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hδ).eventually_ge_atTop 6
  have hW₂ : ∀ᶠ W : ℕ in atTop, 32*Real.log 8 ≤ (W : ℝ)*η^2 :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (sq_pos_of_pos hη)).eventually_ge_atTop _
  have hW₃ := kernelTableLogCoefficient_eventually_small δ D η τ hτ
  obtain ⟨W₀,hLarge⟩ := eventually_atTop.mp (hW₁.and (hW₂.and hW₃))
  refine ⟨W₀,?_⟩
  intro k hk₀ n hk z hz y hy θ hθ hθ'
  let W := k+1
  let s := (W : ℝ)*η^2/32
  have hW : (0 : ℝ)<W := by unfold W; positivity
  have hs : 0 < s := by unfold s; positivity
  have hh := hLarge W (hk₀.trans (Nat.le_succ _))
  have h := kernelNormalizedTable_expectedBad_le hk z δ D η hδ hz hh.1 hD y hy θ hθ hθ'
    hη hη' hh.2.1
  refine h.trans ((div_le_div_of_nonneg_right (kernelTableEnvelope_logRatio_le W n δ D hδ) hs.le).trans ?_)
  rw [add_div,mul_div_assoc]
  have hEnd : 2*(W : ℝ)*Real.log 3/s = 64*Real.log 3/η^2 := by
    unfold s
    field_simp [hW.ne',hη.ne']
    norm_num
  rw [hEnd,add_comm]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hh.2.2 (by positivity)).trans_eq (mul_comm _ _))

end NHBandPoisson
