module

public import NHBandPoisson.ExpandedPoissonExterior
public import NHBandPoisson.ExpandedPoissonShift
public import NHBandPoisson.PoissonDirectionRate

/-! The two scales in Section 7.2, Step 2. The same logarithmic estimate
applies whether the length is above or below the exponential threshold. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace NHBandPoisson.ExpandedPoisson

variable {W n : ℕ} {δ c : ℝ}

theorem integral_of_nonneg_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) {C : ℝ} (hC : 0 ≤ C)
    (h : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal C) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ C := by
  have hp' : 0 ≤ᵐ[μ] f := ae_of_all _ hp
  have hi : Integrable f μ := ⟨hf.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hp').mpr
    (h.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi,(ENNReal.ofReal_le_ofReal_iff hC).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hi hp']

def shiftScale (c : ℝ) (W n : ℕ) : ℝ :=
  if Real.log (2*n) ≤ c*W then 1 else 3*W+1

theorem shiftScale_one (c : ℝ) (W n : ℕ) : 1 ≤ shiftScale c W n := by
  unfold shiftScale
  split <;> linarith [Nat.cast_nonneg (α:=ℝ) W]

theorem shiftScale_short (hc : 0<c) :
    ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 0<n → n≤W^2 → shiftScale c W n = 1 := by
  have h := (direction_exp_rate 2 hc 2).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with W hW n hn hn'
  change (W:ℝ)^2 * (2*Real.exp (-c*W)) < 1 at hW
  rw [neg_mul,Real.exp_neg,← mul_assoc,← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _),one_mul] at hW
  unfold shiftScale
  apply ite_eq_left
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  have hn₁ : (n:ℝ) ≤ (W:ℝ)^2 := by exact_mod_cast hn'
  linarith

theorem shiftScale_bound (hc : 0<c) (hn : 0<n) (W : ℕ) :
    shiftScale c W n ≤ (1/Real.log 2 + 3/c) * Real.log (2*n) := by
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hL₀ : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hL : Real.log 2 ≤ Real.log (2*n) := Real.log_le_log (by norm_num) (by linarith)
  have h₁ : 1 ≤ 1/Real.log 2 * Real.log (2*n) := by
    rw [one_div,inv_mul_eq_div]
    exact (one_le_div hL₀).mpr hL
  rw [shiftScale,add_mul]
  split
  · exact h₁.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (hL₀.le.trans hL)))
  · rename_i h
    have hW : (W:ℝ) ≤ Real.log (2*n)/c :=
      (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact le_of_not_ge h)
    rw [show 3/c * Real.log (2*n) = 3*(Real.log (2*n)/c) by ring]
    linarith

theorem exterior_log_le (hW : 0<W) (hδ : 0<δ) (z : ℂ) (hz : z∈bulk δ)
    (i : Site W n) {D : ℝ} (hD : 0 ≤ D)
    (h : Real.log (2*n) ≤ c*W →
      (∫⁻ p, ENNReal.ofReal (probeOpenShift i z p) ∂probeExteriorLaw i) ≤ ENNReal.ofReal D) :
    Integrable (fun p ↦ Real.log (1 + probeOpenShift i z p)) (probeExteriorLaw i) ∧
      (∫ p, Real.log (1 + probeOpenShift i z p) ∂probeExteriorLaw i) ≤
        D + Real.log (shiftScale c W n) := by
  have hp (p : probeOpenExterior i) : 0 ≤ probeOpenShift i z p := by
    unfold probeOpenShift probeShiftCost
    positivity
  have hf : Measurable (fun p ↦ Real.log (1 + probeOpenShift i z p)) :=
    (measurable_const.add (measurable_probeOpenShift i z)).log
  refine integral_of_nonneg_le hf
    (fun p ↦ Real.log_nonneg (le_add_of_nonneg_right (hp p)))
    (add_nonneg hD (Real.log_nonneg (shiftScale_one _ _ _))) ?_
  unfold shiftScale
  split
  · rename_i hl
    rw [Real.log_one,add_zero]
    refine (lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal ?_).trans (h hl)
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1+probeOpenShift i z p by linarith [hp p])]
  · refine le_trans (b:=∫⁻ _p, ENNReal.ofReal (D + Real.log (3*W+1)) ∂probeExteriorLaw i) ?_
      (by rw [lintegral_const,measure_univ,mul_one])
    refine lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal ?_
    have ht := probeOpenShift_le_share hW i hδ hz p
    have hu : probeMatrixShare i z (probeOpenBase i p) ≤ 1 :=
      (growingDensityPinShare_pinned_mem_Ioc _ _ _).2
    refine le_trans (Real.log_le_log (by linarith [hp p]) ?_) (le_add_of_nonneg_left hD)
    linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) W)]

end NHBandPoisson.ExpandedPoisson
