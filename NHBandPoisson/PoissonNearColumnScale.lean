module

public import NHBandPoisson.PoissonNearPartition

/-! The exponential comparison in (6.4) has no polynomial prefactor.
Consequently even K = 1 suffices in the error term to obtain (7.5).
The statements here hold for arbitrarily slow divergence of N/W². -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem tendsto_poissonNear_rim_bound {W L : ℕ→ℕ}
    (hb : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop) :
    Tendsto (fun n ↦ 24/Real.sqrt (poissonAspectRoot (W n) (L n))) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using
    (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hb)).const_mul 24

theorem tendsto_poissonCoreDepth_div_width {W L : ℕ→ℕ} (hW : ∀ n,1≤W n)
    (hb : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop) :
    Tendsto (fun n ↦ (poissonCoreDepth (W n) (L n):ℝ)/W n) atTop atTop :=
  tendsto_atTop_mono (fun n ↦ poissonCoreDepth_ge (hW n) (L n)) (Real.tendsto_sqrt_atTop.comp hb)

theorem tendsto_poissonNear_column_error {W L : ℕ→ℕ}
    (hW : ∀ n,1≤W n) (hL : ∀ n,1≤L n)
    (hb : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop)
    (hNear : ∀ n,poissonAspectRoot (W n) (L n)^3≤(W n:ℝ))
    {c : ℝ} (hc : 0<c) (C D : ℝ) :
    Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)*
      (C*Real.exp (-c*(poissonCoreDepth (W n) (L n):ℝ)/W n)+D/(W n:ℝ))) atTop (𝓝 0) := by
  let b n := poissonAspectRoot (W n) (L n)
  have hpos n : 0<b n := poissonAspectRoot_pos (hW n) (hL n)
  have hexp : Tendsto (fun n ↦ b n*Real.exp (-c*Real.sqrt (b n))) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 c hc).comp
      (Real.tendsto_sqrt_atTop.comp hb)
    refine ht.congr fun n ↦ ?_
    change Real.sqrt (b n)^(2:ℝ)*Real.exp (-c*Real.sqrt (b n)) = _
    rw [Real.rpow_two,Real.sq_sqrt (hpos n).le]
  have hmain : Tendsto (fun n ↦ b n*Real.exp (-c*(poissonCoreDepth (W n) (L n):ℝ)/W n))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ mul_nonneg (hpos n).le (Real.exp_nonneg _)) (fun n ↦ ?_) hexp
    apply mul_le_mul_of_nonneg_left _ (hpos n).le
    rw [Real.exp_le_exp,mul_div_assoc]
    exact mul_le_mul_of_nonpos_left (poissonCoreDepth_ge (hW n) (L n)) (neg_nonpos.mpr hc.le)
  have hrem : Tendsto (fun n ↦ b n/(W n:ℝ)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n ↦ (b n^2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp hb)
    refine squeeze_zero (fun n ↦ div_nonneg (hpos n).le (Nat.cast_nonneg _)) (fun n ↦ ?_) ht
    have hi := hpos n
    calc
      _ ≤ b n/b n^3 := div_le_div_of_nonneg_left hi.le (by positivity) (hNear n)
      _ = _ := by field_simp
  have h := (hmain.const_mul C).add (hrem.const_mul D)
  rw [mul_zero,mul_zero,add_zero] at h
  exact h.congr fun n ↦ by unfold b; ring

/-- The estimate after summing the per-column expectations. The normalization
in the residue test is W√N, so there is still no power of W to absorb. -/
theorem tendsto_poissonNear_total_column_error {W L : ℕ→ℕ}
    (hW : ∀ n,1≤W n) (hL : ∀ n,1≤L n)
    (hb : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop)
    (hNear : ∀ n,poissonAspectRoot (W n) (L n)^3≤(W n:ℝ))
    {c : ℝ} (hc : 0<c) (C D : ℝ) (E : ℕ→ℝ) (hE : ∀ n,0≤E n)
    (hBound : ∀ᶠ n in atTop,E n ≤ ((W n*L n:ℕ):ℝ)*
      (C*Real.exp (-c*(poissonCoreDepth (W n) (L n):ℝ)/W n)+D/(W n:ℝ))) :
    Tendsto (fun n ↦ E n/((W n:ℝ)*Real.sqrt ((W n*L n:ℕ):ℝ))) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (hE n) (by positivity)) ?_
    (tendsto_poissonNear_column_error hW hL hb hNear hc C D)
  filter_upwards [hBound] with n hn
  have hw : (0:ℝ)<W n := by exact_mod_cast (show 0<W n from hW n)
  have hN : (0:ℝ)<((W n*L n:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (hW n) (hL n)
  apply (div_le_iff₀ (mul_pos hw (Real.sqrt_pos_of_pos hN))).mpr
  refine hn.trans_eq ?_
  rw [poissonAspectRoot]
  generalize C*Real.exp _+_ = t
  field_simp
  rw [Real.sq_sqrt hN.le,mul_comm]

end NHBandPoisson
