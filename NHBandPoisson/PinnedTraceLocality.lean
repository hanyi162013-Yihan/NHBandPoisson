module

public import NHBandPoisson.PinnedNormalizedDiagonalDecay

/-! Summing the normalized diagonals gives bounded trace moments and
an exponentially small second moment for the trace change. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

variable {Ω : Type*} [MeasurableSpace Ω] {W ℓ : ℕ}

theorem lintegral_ofReal_normalizedTrace_pow_le_spatial
    (μ : Measure Ω) (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (l r : Ω → BandVector W ℓ)
    (a : Site W ℓ) (ha : R a.1 a.1) (hl : ∀ ω, l ω a=1) (hr : ∀ ω, r ω a=1)
    (hL : ∀ i, Measurable (fun ω ↦ l ω i)) (hR : ∀ i, Measurable (fun ω ↦ r ω i))
    {q : ℝ} (hq : 0≤q) (hq' : q≤1/2) (P t K : ℝ) (hP : 1≤P) (ht : 0≤t) (hK : 1≤K)
    (d : Site W ℓ → ℕ) (hSum : (∑ i, Real.exp (-(t/8)*(d i : ℝ)))≤K)
    (hLSp : ∀ i, (∫⁻ ω, scalarSquarePower q (l ω i) ∂μ)≤ENNReal.ofReal (P*Real.exp (-t*(d i : ℝ))))
    (hRSp : ∀ i, (∫⁻ ω, scalarSquarePower q (r ω i) ∂μ)≤ENNReal.ofReal (P*Real.exp (-t*(d i : ℝ))))
    {k : ℕ} (hk : 0<k) (hk' : k≤8) :
    (∫⁻ ω, ENNReal.ofReal (‖(normalizedPinnedOuterProduct R (l ω) (r ω)).trace‖^k) ∂μ)≤
      ENNReal.ofReal (P*K^8) := by
  let A (ω : Ω) := normalizedPinnedOuterProduct R (l ω) (r ω)
  have hA : Measurable A := measurable_normalizedPinnedOuterProduct R l r hL hR
  have hk₁ : (1:ℝ)≤k := by exact_mod_cast hk
  have hkR : (k:ℝ)≤8 := by exact_mod_cast hk'
  have hqk : 2*(q/2)≤k := by linarith
  have hM (i : Site W ℓ) : (∫⁻ ω, scalarSquarePower (q/2) (A ω i i) ∂μ)≤
      ENNReal.ofReal (P*Real.exp (-(0:ℝ)-t*(d i : ℝ))) := by
    rw [neg_zero,zero_sub,← neg_mul]
    exact lintegral_normalizedPinnedOuterProduct_diag_spatial_le μ R l r a i ha hl hr (hL i) (hR i) hq _
      (hLSp i) (hRSp i)
  have hS : (∑ i, Real.exp (-(t/(k:ℝ))*(d i : ℝ)))≤K :=
    (sum_exp_decay_decreasing d (div_le_div_of_nonneg_left ht (by linarith) hkR)).trans hSum
  have h := lintegral_ofReal_trace_norm_pow_le_expEnvelope μ A
    (fun i ↦ hA.eval_matrix (i := i) (j := i)) d P 0 t (zero_le_one.trans hP)
    (show 0≤q/2 by positivity) hk hqk (B := 1) zero_le_one
    (fun i ↦ Filter.Eventually.of_forall (fun ω ↦
      norm_normalizedPinnedOuterProduct_diag_le_one R (l ω) (r ω) a i ha (hl ω) (hr ω))) hM
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  simp only [Real.one_rpow,one_mul,neg_zero,Real.exp_zero,mul_one]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _) hS k).trans
      (pow_le_pow_right₀ hK hk')) (zero_le_one.trans hP)

set_option maxHeartbeats 600000 in
theorem lintegral_ofReal_normalizedTrace_sub_sq_le
    (μ : Measure Ω) (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (l r l' r' : Ω → BandVector W ℓ)
    (a : Site W ℓ) (ha : R a.1 a.1)
    (hl : ∀ ω, l ω a=1) (hr : ∀ ω, r ω a=1) (hl' : ∀ ω, l' ω a=1) (hr' : ∀ ω, r' ω a=1)
    (hL : ∀ i, Measurable (fun ω ↦ l ω i)) (hR : ∀ i, Measurable (fun ω ↦ r ω i))
    (hL' : ∀ i, Measurable (fun ω ↦ l' ω i)) (hR' : ∀ i, Measurable (fun ω ↦ r' ω i))
    {q : ℝ} (hq : 0<q) (hq' : q≤1/2)
    (P h t K : ℝ) (hP : 1≤P) (ht : 0≤t) (hK : 1≤K) (d : Site W ℓ → ℕ)
    (hSum : (∑ i, Real.exp (-(t/4)*(d i : ℝ)))≤K)
    (hLSp : ∀ i, (∫⁻ ω, scalarSquarePower q (l ω i) ∂μ)≤ENNReal.ofReal (P*Real.exp (-t*(d i : ℝ))))
    (hRSp : ∀ i, (∫⁻ ω, scalarSquarePower q (r ω i) ∂μ)≤ENNReal.ofReal (P*Real.exp (-t*(d i : ℝ))))
    (hLSp' : ∀ i, (∫⁻ ω, scalarSquarePower q (l' ω i) ∂μ)≤ENNReal.ofReal (P*Real.exp (-t*(d i : ℝ))))
    (hRSp' : ∀ i, (∫⁻ ω, scalarSquarePower q (r' ω i) ∂μ)≤ENNReal.ofReal (P*Real.exp (-t*(d i : ℝ))))
    (hDL : ∀ i, (∫⁻ ω, scalarSquarePower q (l ω i-l' ω i) ∂μ)≤ENNReal.ofReal (P*Real.exp (-h)))
    (hDR : ∀ i, (∫⁻ ω, scalarSquarePower q (r ω i-r' ω i) ∂μ)≤ENNReal.ofReal (P*Real.exp (-h))) :
    (∫⁻ ω, ENNReal.ofReal (‖(normalizedPinnedOuterProduct R (l ω) (r ω)).trace-
      (normalizedPinnedOuterProduct R (l' ω) (r' ω)).trace‖^2) ∂μ)≤
      ENNReal.ofReal (64*P^4*K^4*Real.exp (-h/8)) := by
  let A (ω : Ω) := normalizedPinnedOuterProduct R (l ω) (r ω)
  let B (ω : Ω) := normalizedPinnedOuterProduct R (l' ω) (r' ω)
  let D (ω : Ω) := A ω-B ω
  let C := 16*P^4*K^2
  have hA : Measurable A := measurable_normalizedPinnedOuterProduct R l r hL hR
  have hB : Measurable B := measurable_normalizedPinnedOuterProduct R l' r' hL' hR'
  have hD (i : Site W ℓ) : Measurable (fun ω ↦ D ω i i) :=
    (hA.eval_matrix (i := i) (j := i)).sub (hB.eval_matrix (i := i) (j := i))
  have hSup (i : Site W ℓ) : ∀ᵐ ω ∂μ, ‖D ω i i‖≤2 := by
    apply Filter.Eventually.of_forall
    intro ω
    change ‖A ω i i-B ω i i‖≤2
    exact (norm_sub_le _ _).trans (by
      have h₁ := norm_normalizedPinnedOuterProduct_diag_le_one R (l ω) (r ω) a i ha (hl ω) (hr ω)
      have h₂ := norm_normalizedPinnedOuterProduct_diag_le_one R (l' ω) (r' ω) a i ha (hl' ω) (hr' ω)
      have ht : (1:ℝ)+1=2 := by norm_num
      exact (add_le_add h₁ h₂).trans_eq ht)
  have hM (i : Site W ℓ) : (∫⁻ ω, scalarSquarePower (q/2) (D ω i i) ∂μ)≤
      ENNReal.ofReal (C*Real.exp (-(h/8)-(t/2)*(d i : ℝ))) := by
    simpa only [C,D,A,B,Matrix.sub_apply,neg_div] using lintegral_normalizedPinnedOuterProduct_diag_sub_spatialCut_le
      μ R l r l' r' a i ha hl hr hl' hr' hL hR hL' hR' hq hq' P h t K hP ht hK d hSum
      hLSp hRSp hLSp' hRSp' hDL hDR
  have h := lintegral_ofReal_trace_norm_pow_le_expEnvelope μ D hD d C (h/8) (t/2)
    (by unfold C; positivity) (q := q/2) (B := 2) (k := 2)
    (by positivity) (by decide) (by linarith) (by norm_num) hSup hM
  change (∫⁻ ω, ENNReal.ofReal (‖(A ω).trace-(B ω).trace‖^2) ∂μ)≤_
  simp_rw [← Matrix.trace_sub,show ∀ ω, A ω-B ω=D ω from fun _ ↦ rfl]
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have h₂ : (2:ℝ)^((2:ℝ)-2*(q/2))≤4 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (show 2-2*(q/2)≤2 by linarith)).trans_eq ?_
    norm_num
  have hS := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _) hSum 2
  simp only [Nat.cast_ofNat,show t/2/2=t/4 by ring,neg_div] at hS ⊢
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (by unfold C; positivity))
    (Real.exp_nonneg _)) hS (by positivity) (by positivity)).trans_eq ?_
  unfold C
  ring

end NHBandPoisson
