module

public import NHBandPoisson.RevisedOpenAllocationTail

/-! Integrate the conditional allocation bound where the profile is
good and the uncut determinant bound on its complement. The constants
are uniform throughout a sufficiently small bulk disk. -/

@[expose] public noncomputable section

open MeasureTheory Metric Finset
open scoped ENNReal

namespace NHBandPoisson.RevisedOpen

variable {k n : ℕ} {δ θ T r : ℝ} {z : ℂ} {A : Finset (Fin (n+1))}

theorem joint_tail (hc : CutScale δ θ T) (h : Ready (k+1) δ (‖z‖^2)) (hδ' : δ≤1)
    (hn : 3≤n+1) (hs : n+1≤(k+1)^2)
    (A : Finset (Fin (n+1))) (i : Fin (n+1)) :
    (∫⁻ y,commonWeight (k+1) z y*ENNReal.ofReal (discardFunction k A θ (8*T) i z y)) ≤
      ENNReal.ofReal (2*((k+1:ℕ):ℝ)⁻¹^8) *
        ∫⁻ y,commonWeight (k+1) z y*ENNReal.ofReal (markedFunction k i z y) := by
  let U (y : Fin n → ℝ) := commonWeight (k+1) z y*ENNReal.ofReal (markedFunction k i z y)
  let D (y : Fin n → ℝ) := commonWeight (k+1) z y*ENNReal.ofReal (discardFunction k A θ (8*T) i z y)
  let B := badProfile (k+1) n θ T
  let t := ((k+1:ℕ):ℝ)⁻¹^8
  have ht : 0≤t := by unfold t;positivity
  have h₁ : (∫⁻ y in B,D y) ≤ ENNReal.ofReal t * ∫⁻ y,U y := by
    refine le_trans (b:=∫⁻ y in B,U y) ?_ (mark_tail h.scales.positive hδ' h.scales.bulk
      h.scales.log h.large hc.toProfileScale (by omega) hs i)
    exact lintegral_mono fun _ ↦ mul_le_mul' le_rfl
      (ENNReal.ofReal_le_ofReal (discardFunction_le (by omega) A i))
  have h₂ : (∫⁻ y in Bᶜ,D y) ≤ ENNReal.ofReal t * ∫⁻ y,U y := by
    refine le_trans (b:=∫⁻ y in Bᶜ,ENNReal.ofReal t * U y) ?_ ?_
    · refine lintegral_mono_ae ((ae_restrict_mem measurableSet_badProfile.compl).mono fun y hy ↦ ?_)
      have hg := ENNReal.ofReal_le_ofReal (discardFunction_good hc h hδ' hn hs hy A i)
      rw [ENNReal.ofReal_mul ht] at hg
      exact (mul_le_mul' le_rfl hg).trans_eq (mul_left_comm _ _ _)
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
  rw [← lintegral_add_compl D (show MeasurableSet B from measurableSet_badProfile),two_mul,
    ENNReal.ofReal_add ht ht,add_mul]
  exact add_le_add h₁ h₂

theorem joint_disk (hc : CutScale δ θ T) (h : ∀ w∈ball z r,Ready (k+1) δ (‖w‖^2)) (hδ' : δ≤1)
    (hn : 3≤n+1) (hs : n+1≤(k+1)^2) (A : Finset (Fin (n+1))) (i : Fin (n+1)) :
    gaussianDisk k n z r (discardFunction k A θ (8*T) i) ≤
      ENNReal.ofReal (2*((k+1:ℕ):ℝ)⁻¹^8)*gaussianDisk k n z r (markedFunction k i) := by
  rw [gaussianDisk,gaussianDisk,mul_left_comm (ENNReal.ofReal _),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul' le_rfl (lintegral_mono_ae ((ae_restrict_mem measurableSet_ball).mono
    fun w hw ↦ joint_tail hc (h w hw) hδ' hn hs A i))

theorem mark_loss (hc : CutScale δ θ T) (h : ∀ w∈ball z r,Ready (k+1) δ (‖w‖^2)) (hδ' : δ≤1)
    (hn : 3≤n+1) (hs : n+1≤(k+1)^2) (hr : 0<r) (A : Finset (Fin (n+1))) (i : Fin (n+1)) :
    loss k n A θ (8*T) z r (some i)≤2*((k+1:ℕ):ℝ)⁻¹^8*((n+1:ℕ):ℝ)⁻¹ := by
  let F := discarded (k+1) A (threshold (k+1) θ (8*T)) (some i) (retained (k+1) n θ (8*T))
  let ν := countMeasure k n z r
  have hf : Expansion k (discardFunction k A θ (8*T) i) F := fun _ _ ↦ rfl
  have hp (ω) (hω : ∀ j,0<ω.2.1 j) : 0≤F ω := (discarded_unit A i hω).1
  have hp' : ∀ᵐ ω ∂ν,0≤F ω := countMeasure_pos.mono hp
  have hn' : 0<n := by omega
  have hi : Integrable F ν := loss_integrable hn' hr _
  have hd := hf.lintegral (z:=z) (r:=r) (measurable_discarded measurableSet_retained) hp
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp'] at hd
  have he : Expansion k (markedFunction k i) (uncut (k+1) A (some i)) := exactCounts k hn' A (some i)
  have hu := he.lintegral (z:=z) (r:=r) (measurable_uncut _) (uncut_nonneg _)
  obtain ⟨hu',hb⟩ := (exactCounts k hn' A).mark (z:=z) hn' hr i
  rw [← ofReal_integral_eq_lintegral_ofReal hu' (countMeasure_pos.mono (uncut_nonneg _)),hb] at hu
  have ht := (mul_le_mul' (le_refl (areaScale k n r)) (joint_disk hc h hδ' hn hs A i))
  rw [← hd,mul_left_comm,← hu] at ht
  have hcap := ENNReal.ofReal_le_ofReal (blockMean_cap (Nat.succ_pos k) (Nat.succ_pos n) i z hr)
  have hlt := ht.trans (mul_le_mul' le_rfl hcap)
  rw [← ENNReal.ofReal_mul (by positivity)] at hlt
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlt

end NHBandPoisson.RevisedOpen
