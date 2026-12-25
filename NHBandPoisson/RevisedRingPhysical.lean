module

public import NHBandPoisson.RevisedRingScales

/-! Pass from (C.1) and typical forced counts to the pointwise table
comparison. The only data are positive masses and the forced counts. -/

@[expose] public noncomputable section

open NHBandPoisson.RevisedOpen
open scoped Fin.NatCast Fin.CommRing

namespace NHBandPoisson.RevisedRing

abbrev Position (n : ℕ) := (Fin n → ℝ) × (Fin n → ℕ)

variable {W n : ℕ} [NeZero n] {δ T η : ℝ} {z : ℂ} {ω : Position n}

def good (W : ℕ) (z : ℂ) (T η : ℝ) (ω : Position n) : Prop :=
  ∀ i, 0 < ω.1 i ∧ |Real.log (ω.1 (i+1)) - Real.log (ω.1 i)| ≤ T*η ∧
    |(ω.2 i:ℝ) - W*‖z‖^2| ≤ T*η*W

def physical (W : ℕ) (z : ℂ) (T η : ℝ) (ω : Position n) : Profile W n :=
  ⟨ω.1, ω.2, ‖z‖^2,
    cutoff Adjacent (windowWidth η) (W*(1-‖z‖^2)/3) (innerRadius W T η),
    outer (windowWidth η) (innerRadius W T η)⟩

omit [NeZero n] in
private theorem local_gap {x y S d : ℝ}
    (hx : 0 < x) (hy : 0 < y) (h₁ : x ≤ S) (h₂ : y ≤ S)
    (h : |Real.log x - Real.log y| ≤ d) : |x-y| ≤ d*S := by
  have h₀ := (abs_nonneg _).trans h
  have he (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h' : Real.log a - Real.log b ≤ d)
      (hs : a ≤ S) : a-b ≤ d*S := by
    have h₃ := Real.add_one_le_exp (Real.log b - Real.log a)
    rw [Real.exp_sub, Real.exp_log hb, Real.exp_log ha, le_div_iff₀ ha] at h₃
    linarith only [h₃,mul_le_mul_of_nonneg_right h' ha.le,mul_le_mul_of_nonneg_left hs h₀]
  exact abs_sub_le_iff.mpr ⟨he _ _ hx hy (abs_le.mp h).2 h₁,
    he _ _ hy hx (by linarith [(abs_le.mp h).1]) h₂⟩

omit [NeZero n] in
private theorem shares {x y z d : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h₁ : |Real.log y - Real.log x| ≤ d) (h₂ : |Real.log z - Real.log y| ≤ d) :
    let S := x+y+z
    |x/S-1/3| ≤ d ∧ |z/S-1/3| ≤ d ∧ |y/S-1/3| ≤ d := by
  let S := x+y+z
  have hS : 0 < S := by unfold S; positivity
  have h₁' := abs_le.mp (local_gap (S := S) hy hx
    (by unfold S; linarith) (by unfold S; linarith) h₁)
  have h₂' := abs_le.mp (local_gap (S := S) hz hy
    (by unfold S; linarith) (by unfold S; linarith) h₂)
  have he (a : ℝ) : |a/S-1/3| = |a-S/3|/S := by
    rw [← abs_of_pos hS, ← abs_div, abs_of_pos hS]
    congr 1
    field_simp
  dsimp only
  rw [he,he,he,div_le_iff₀ hS,div_le_iff₀ hS,div_le_iff₀ hS,
    abs_le,abs_le,abs_le]
  unfold S at *
  obtain ⟨ha,hb⟩ := h₁'
  obtain ⟨hc,hd⟩ := h₂'
  constructor
  · constructor <;> linarith
  · constructor <;> constructor <;> linarith

theorem physical_typical (h : Large W δ T η) (hδ : 0 < δ)
    (hz : z ∈ bulk δ) (hg : good W z T η ω) :
    (physical W z T η ω).Typical δ (T+10) η := by
  have hW : 0 < W := lt_trans zero_lt_one h.width
  have hW' : 0 < (W:ℝ) := by positivity
  have hbulk : δ ≤ 1 - ‖z‖^2 := by linarith [show ‖z‖^2 ≤ 1-δ from hz]
  have hδ' : δ ≤ 1 := by linarith [sq_nonneg ‖z‖]
  have hwin : (physical W z T η ω).Window (windowWidth η) (innerRadius W T η) := ⟨rfl,rfl⟩
  refine ⟨fun i ↦ (hg i).1, sq_nonneg _, hbulk, h.enlargement hδ',
    hwin.cutoff_bounds (windowWidth_pos h.pos), fun i ↦ ?_⟩
  have hp (i) := (hg i).1
  have hleft := (hg (i-1)).2.1
  rw [sub_add_cancel] at hleft
  obtain ⟨hp₁,hs₁,hx₁⟩ := shares (hp (i-1)) (hp i) (hp (i+1)) hleft (hg i).2.1
  have hlo : T*η ≤ (T+10)*η := by linarith [h.pos]
  refine ⟨hp₁.trans hlo, hs₁.trans hlo, hx₁.trans hlo, ?_⟩
  have hl := (hg i).2.2
  have hs : T*η ≤ δ := (hlo.trans h.small).trans (by linarith)
  have hle : ω.2 i ≤ W := by
    have hle' : (ω.2 i:ℝ) ≤ W := by
      linarith only [(abs_le.mp hl).2, mul_le_mul_of_nonneg_left (hs.trans hbulk) hW'.le]
    exact_mod_cast hle'
  change |((W-ω.2 i:ℕ):ℝ)/W - (1-‖z‖^2)| ≤ _
  rw [Nat.cast_sub hle, div_sub' hW'.ne',
    show (W:ℝ)-ω.2 i-W*(1-‖z‖^2) = -((ω.2 i:ℝ)-W*‖z‖^2) by ring,
    abs_div,abs_of_pos hW',abs_neg,div_le_iff₀ hW']
  exact hl.trans (mul_le_mul_of_nonneg_right hlo hW'.le)

theorem physical_comparison (h : Large W δ T η) (hδ : 0 < δ) (hT : 0 ≤ T)
    (hn : W ≤ n) (hz : z ∈ bulk δ) (hg : good W z T η ω) :
    let f := physical W z T η ω
    0 ≤ f.markPlus ∧ |f.intensity - f.mark/(1-‖z‖^2)| ≤
      rateConstant δ (T+10) * (η+η^3*n) * f.markPlus := by
  have hW := zero_lt_one.trans h.width
  have hn' := h.width.trans_le hn
  have hT' : 1 ≤ T+10 := by linarith
  have hf := physical_typical h hδ hz hg
  have hwin : (physical W z T η ω).Window (windowWidth η) (innerRadius W T η) := ⟨rfl,rfl⟩
  have hs := hf.switches hW hδ hT' h.pos h.small h.cells h.quadratic hwin
    (windowWidth_pos h.pos) (windowWidth_bound h.pos)
  have hm := hf.mark_bounds hn' hδ h.small
  have hp := hm.1.trans hm.2
  have hη : η ≤ 1 := by
    have hδ' : δ ≤ 1 := by linarith [show ‖z‖^2 ≤ 1-δ from hz, sq_nonneg ‖z‖]
    linarith [h.small,le_mul_of_one_le_left h.pos.le hT']
  exact ⟨hp, (hf.estimate hn' hW hδ h.pos hT' h.linear hn h.small hs).trans
    (mul_le_mul_of_nonneg_right (localCost_bound n hδ (by positivity) h.pos hη) hp)⟩

end NHBandPoisson.RevisedRing
