module

public import NHBandPoisson.PoissonPotentialSlope
public import NHBandPoisson.GrowingDensityPinnedBranchTail

/-! Section 4.1, Step 3 for an individual branch with the missing direction fixed.
Only one bond of the oriented translation can touch its starting vertex.
This controls the change of the potential derivative for every profile, even
at an endpoint or when the two vertices coincide. -/

@[expose] public noncomputable section

open Filter Set

namespace NHBandPoisson

variable {n : ℕ}

/-- The coefficient at the pin contributes to at most one shifted edge. -/
theorem probe_pinned_edgeScore_sum (r j : Fin (n+1)) {q u : ℝ}
    (hq : 0 ≤ q) (hu : 0 ≤ u) (Y : Fin n → ℝ) :
    |∑ i, probeRatioDirection r j i *
      (openPathEdgeScore (growingDensityPinEnergyCoefficient r q u) Y i -
        openPathEdgeScore (fun _ ↦ q) Y i)| ≤ 6*q*u := by
  let e := if r.val ≤ j.val then r.val else r.val-1
  have he (i : Fin n) (hi : i.val ≠ e) (h : probeRatioDirection r j i ≠ 0) :
      i.castSucc ≠ r ∧ i.succ ≠ r := by
    unfold probeRatioDirection at h
    unfold e at hi
    simp only [ne_eq,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ]
    split_ifs at h hi <;> norm_num at h <;> omega
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans
    (b := ∑ i : Fin n, if i.val = e then 6*q*u else 0) (Finset.sum_le_sum ?_) ?_)
  · intro i _
    by_cases hi : i.val = e
    · rw [ite_eq_left hi,abs_mul,abs_sub_comm]
      exact (mul_le_of_le_one_left (abs_nonneg _) (probeRatioDirection_abs r j i)).trans
        (growingDensityPin_abs_edgeScore_sub_le r hq hu Y i)
    rw [ite_eq_right hi]
    by_cases h : probeRatioDirection r j i = 0
    · simp [h]
    obtain ⟨hl,hr⟩ := he i hi h
    simp [openPathEdgeScore,growingDensityPinEnergyCoefficient,hl,hr]
  · rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    refine mul_le_of_le_one_left (by positivity) ?_
    norm_cast
    apply Finset.card_le_one.mpr
    intro i hi l hl
    exact Fin.ext ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hl).2.symm)

/-- Uniform comparison after restoring the displacement and the inverse temperature. -/
theorem probe_branch_energy_error (r j : Fin (n+1)) {w δ q u p : ℝ}
    (hw : 0<w) (hδ : 0<δ) (hq : q ∈ Icc 0 (1-δ)) (hu : u ∈ Icc (0:ℝ) 1)
    (hp : |p| ≤ 1) (Y : Fin n → ℝ) :
    let x := probeRatioShift r j w q p
    |w * (∑ i, x i * openPathEdgeScore (growingDensityPinEnergyCoefficient r q u) Y i) -
      w * (∑ i, x i * openPathEdgeScore (fun _ ↦ q) Y i)| ≤ 12/δ := by
  intro x
  let α := 2*(1-q)/3
  have ha : 0<α := by unfold α; linarith [hq.2]
  have hp' : |p/α| ≤ 2/δ := by
    rw [abs_div,abs_of_pos ha,div_le_div_iff₀ ha hδ]
    unfold α
    linarith [mul_le_mul_of_nonneg_right hp hδ.le,hq.2]
  have h6 : 6*q*u ≤ 6 := by
    have h := mul_le_of_le_one_right (mul_nonneg (by norm_num : (0:ℝ)≤6) hq.1) hu.2
    linarith [hq.2]
  have hx (i : Fin n) : x i = p/(w*α)*probeRatioDirection r j i := rfl
  rw [← mul_sub,← Finset.sum_sub_distrib]
  simp_rw [← mul_sub,hx,mul_assoc (p/(w*α)),← Finset.mul_sum]
  rw [← mul_assoc,show w*(p/(w*α)) = p/α by field_simp,abs_mul]
  exact (mul_le_mul hp' ((probe_pinned_edgeScore_sum r j hq.1 hu.1 Y).trans h6)
    (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- Translated potential slope, uniform in the exceptional coefficient and in
the whole oriented segment, with the same cubic error as for the ordinary path. -/
theorem probe_branch_potential_slope {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 0<n → n+1 ≤ W^2 →
    ∀ q ∈ Icc (0:ℝ) (1-δ), ∀ r j : Fin (n+1), ∀ u ∈ Icc (0:ℝ) 1,
    ∀ y, ProbeScoreSmall W r q u y → ∀ p : ℝ, |p|≤1 →
    let x := probeRatioShift r j W q p
    let d := (openBlockDistance r j:ℝ)
    let τ := d / probeRatioScale W q
    ∀ t ∈ Icc (0:ℝ) 1,
      |(W:ℝ) * (∑ i, x i * openPathEdgeScore (growingDensityPinEnergyCoefficient r q u)
        (y+t • x) i) - p*(probeLogRatio r j y + p*τ*t)| ≤
      C+C*probeRatioRemainder W*(d/W) := by
  obtain ⟨N,hN⟩ := eventually_probeIncrementScale δ
  let E := (2/δ)*(probeEnergyBase δ + probeEnergyCube δ)
  have hE : 0≤E := mul_nonneg (by positivity)
    (add_nonneg (probeEnergyBase_nonneg hδ) (probeEnergyCube_nonneg hδ))
  have hC : 1<12/δ := (lt_div_iff₀ hδ).mpr (by linarith)
  refine ⟨E+12/δ,add_pos_of_nonneg_of_pos hE (zero_lt_one.trans hC),?_⟩
  filter_upwards [eventually_ge_atTop N] with W hW n hn hn' q hq r j u hu y hy p hp
  intro x d τ t ht
  obtain ⟨hw,he,hg,hg'⟩ := hN W hW
  have hw' : 0 < (W:ℝ) := by positivity
  have h₁ := probePotentialSlope_of_score hw hn hn' he hg hδ hq hp hu hg'
    (le_refl E) r j hy t ht
  have h₂ := probe_branch_energy_error r j hw' hδ hq hu hp (y+t • x)
  have hR : 0 ≤ probeRatioRemainder W * (d/W) := by
    unfold probeRatioRemainder openPathLogCubeCutoff d
    positivity
  refine (abs_sub_le _ _ _).trans ((add_le_add h₂ h₁).trans ?_)
  change 12/δ + (E+E*probeRatioRemainder W*(d/W)) ≤ _
  linarith only [mul_nonneg (show (0:ℝ)≤12/δ by positivity) hR]

end NHBandPoisson
