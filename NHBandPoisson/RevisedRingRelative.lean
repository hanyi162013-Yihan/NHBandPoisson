module

public import NHBandPoisson.RevisedRingTails

/-! A relative bound for the discarded positive mass suffices. The
truncated comparison itself then bounds the uncut spectral density. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace NHBandPoisson.RevisedRing

def RelativeMass : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ A : ℝ, 0 < A → ∃ T ≥ 0, ∃ H ≥ 0, ∀ᶠ W : ℕ in atTop,
    ∀ n : ℕ, ∀ hW : 0<W, W ≤ n+1 → ((n+1:ℕ):ℝ) ≤ A*((W:ℝ)*Real.log (2*(W:ℝ))) →
      ∀ᵐ z : ℂ, z ∈ bulk δ →
       (∫⁻ ω, ENNReal.ofReal (exceptional W z T (columnEta W) ω)
          ∂jointMeasure (firstBandSite hW (Nat.succ_pos n)) z) ≤
        ENNReal.ofReal (H*(W:ℝ)⁻¹^5) * (1 + finiteRingDensity W (n+1) z)

theorem absorb_relative {δ D M q E T H : ℝ}
    (hδ : 0 < δ) (hD : 0 ≤ D) (hM : M ≤ 1) (hq : δ ≤ 1-q)
    (hE : 0 ≤ E) (hT : 0 ≤ T)
    (h : |D-M/(1-q)| ≤ comparisonConstant δ T (H*(1+D))*E)
    (hs : comparisonConstant δ T H * E ≤ 1/2) :
    1+D ≤ 2 + 2/δ := by
  have hb : M/(1-q) ≤ 1/δ :=
    (div_le_div_of_nonneg_right hM (hδ.le.trans hq)).trans
      (div_le_div_of_nonneg_left zero_le_one hδ hq)
  have h₁ : comparisonConstant δ T (H*(1+D)) ≤ (1+D) * comparisonConstant δ T H := by
    unfold comparisonConstant
    have hr := rateConstant_pos hδ (show 0<T+10 by positivity)
    simp only [div_eq_mul_inv]
    linarith only [mul_nonneg hD hr.le]
  have h₂ := mul_le_mul_of_nonneg_right h₁ hE
  rw [mul_assoc] at h₂
  rw [show 2/δ = 2*(1/δ) by ring]
  linarith only [hb,(le_abs_self _).trans h,h₂.trans (mul_le_mul_of_nonneg_left hs (by positivity))]

theorem exceptional_of_relative (h : RelativeMass) : RingExceptionalMass := by
  intro δ hδ hδ' A hA
  obtain ⟨T,hT,H,hH,ht⟩ := h δ hδ hδ' A hA
  refine ⟨T,hT,H*(2+2/δ),by positivity,?_⟩
  let C := comparisonConstant δ T H
  have hC : 0 ≤ C := by
    have hr := rateConstant_pos hδ (show 0<T+10 by positivity)
    unfold C comparisonConstant
    positivity
  have hlim : Tendsto (fun W ↦ C * ((1+A)*columnDensityRate W)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_columnDensityRate.const_mul (1+A)).const_mul C
  filter_upwards [ht, large_eventually hδ hT, eventually_ge_atTop 4, eventually_columnLog,
    hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with W ht hw h₄ hl hs n hW hn hsize
  have hn' : 4≤n+1 := by omega
  have hscale : C * (columnEta W + columnEta W^3*((n+1:ℕ):ℝ)) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (columnRing_error_scale hW hl hsize) hC).trans hs.le
  filter_upwards [ht n hW hn hsize,joint_mark hW hn'] with z ht hm hz
  have hfin := finiteRingDensity_ne_top hW (Nat.succ_pos n) z
  let D := (finiteRingDensity W (n+1) z).toReal
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have he : ENNReal.ofReal (H*(W:ℝ)⁻¹^5) * (1 + finiteRingDensity W (n+1) z) =
      ENNReal.ofReal (H*(1+D)*(W:ℝ)⁻¹^5) := by
    conv_rhs => rw [mul_right_comm H, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add zero_le_one hD, ENNReal.ofReal_one,ENNReal.ofReal_toReal hfin]
  have ht' := (ht hz).trans_eq he
  have hHD : 0 ≤ H*(1+D) := by positivity
  obtain ⟨law⟩ := tableLaw_of_exceptional _ hW hn' hw.pos hHD hm ht'
  have hq : δ ≤ 1-‖z‖^2 := by linarith only [show ‖z‖^2 ≤ 1-δ from hz]
  have hη := hw.pos
  have hb := absorb_relative hδ hD (marked_cap hW (Nat.succ_pos _) z) hq (by positivity)
    hT (law.compare hw hδ hT hHD hn hz) hscale
  exact ht'.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb hH) (by positivity)))

end NHBandPoisson.RevisedRing
