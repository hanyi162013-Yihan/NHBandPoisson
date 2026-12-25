module

public import NHBandPoisson.CriticalRingMesoscopicLogPathTightness

/-! Mesoscopic grid times approximate any fixed time in the unit
interval, with error bounded by the reciprocal arc length. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

def mesoscopicGridSite {L : ℕ} (b : Fin L) (hb : 0 < b.val) (t : unitInterval) : Fin L :=
  ⟨max 1 ⌊(b.val:ℝ)*(t:ℝ)⌋₊,
    (max_le (by omega) (Nat.floor_le_of_le (by
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) t.2.2))).trans_lt b.isLt⟩

theorem mesoscopicGridSite_pos {L : ℕ} (b : Fin L) (hb : 0 < b.val) (t : unitInterval) :
    0 < (mesoscopicGridSite b hb t).val :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem mesoscopicGridSite_le {L : ℕ} (b : Fin L) (hb : 0 < b.val) (t : unitInterval) :
    (mesoscopicGridSite b hb t).val ≤ b.val :=
  max_le (by omega) (Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg _) t.2.2))

def mesoscopicGridTime {L : ℕ} (b : Fin L) (hb : 0 < b.val) (j : Fin L) (hj : j.val ≤ b.val) :
    unitInterval :=
  ⟨(j.val:ℝ)/(b.val:ℝ),div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (Nat.cast_pos.mpr hb)).mpr (Nat.cast_le.mpr hj)⟩

theorem unitIntervalScaledTime_mesoscopicGridTime {L : ℕ} (b : Fin L) (hb : 0 < b.val)
    (j : Fin L) (hj : j.val ≤ b.val) :
    unitIntervalScaledTime (quadraticRingSiteTime b) (mesoscopicGridTime b hb j hj) =
      quadraticRingSiteTime j := by
  apply Subtype.ext
  change (b.val:ℝ)/(L:ℝ)*((j.val:ℝ)/(b.val:ℝ)) = (j.val:ℝ)/(L:ℝ)
  field_simp [(Nat.cast_pos.mpr hb : (0:ℝ) < (b.val:ℝ)).ne']

theorem dist_mesoscopicGridTime_le {L : ℕ} (b : Fin L) (hb : 0 < b.val) (t : unitInterval) :
    dist (mesoscopicGridTime b hb (mesoscopicGridSite b hb t) (mesoscopicGridSite_le b hb t)) t ≤
      (b.val:ℝ)⁻¹ := by
  let B : ℝ := b.val
  let x := B*(t:ℝ)
  let a : ℝ := (⌊x⌋₊:ℕ)
  have hB : 0 < B := Nat.cast_pos.mpr hb
  have hx : 0 ≤ x := mul_nonneg hB.le t.2.1
  have ha : a ≤ x := Nat.floor_le hx
  have hax : x < a+1 := Nat.lt_floor_add_one _
  have hUp : max 1 a ≤ x+1 := max_le (le_add_of_nonneg_left hx) (ha.trans (le_add_of_nonneg_right zero_le_one))
  have hLo : x-1 ≤ max 1 a := (by linarith only [hax] : x-1 ≤ a).trans (le_max_right _ _)
  change |((max 1 ⌊x⌋₊ : ℕ):ℝ)/B-(t:ℝ)| ≤ B⁻¹
  rw [Nat.cast_max,Nat.cast_one,← one_div,abs_le]
  have hRatio : x/B = (t:ℝ) := by
    unfold x
    rw [mul_comm,mul_div_cancel_right₀ _ hB.ne']
  constructor
  · have h := div_le_div_of_nonneg_right hLo hB.le
    rw [sub_div,hRatio] at h
    linarith only [h]
  · have h := div_le_div_of_nonneg_right hUp hB.le
    rw [add_div,hRatio] at h
    linarith only [h]

theorem tendsto_mesoscopicGridTime {L : ℕ → ℕ} (b : ∀ n, Fin (L n)) (hb : ∀ n, 0 < (b n).val)
    (hB : Tendsto (fun n ↦ (b n).val) atTop atTop) (t : unitInterval) :
    Tendsto (fun n ↦ mesoscopicGridTime (b n) (hb n) (mesoscopicGridSite (b n) (hb n) t)
      (mesoscopicGridSite_le (b n) (hb n) t)) atTop (𝓝 t) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ dist_mesoscopicGridTime_le (b n) (hb n) t)
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hB))

end NHBandPoisson
