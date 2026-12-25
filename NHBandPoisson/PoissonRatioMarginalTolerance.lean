module

public import NHBandPoisson.PoissonRatioAll

/-! Section 4.1. An arbitrary tolerance for the derivative of the marginal
logarithmic prefactor. The two bonds at the pin contribute a bounded
amount after rescaling, uniformly in the omitted share. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

theorem probe_marginal_score_sum_tolerance (k : ℕ) (r j : Fin (n+2)) {q δ D ε : ℝ} (hε : 0 < ε) (hδ : 0<δ)
    (hq : q ∈ Icc 0 (1-δ)) (hw : 12 ≤ δ*((k:ℝ)+2)) (hD : 0≤D)
    (y : Fin (n+1) → ℝ) (hy : ∀ i, |y i| ≤ D)
    (hs : ∀ i, k+2 ≤ growingDensityPinBondDepth r i → ∀ b,
      |growingDensityPinnedBranchLogScore (k+2) r b q y i| ≤ ε) :
    |(∑ i, probeRatioDirection r j i * growingDensityPinnedMarginalScore k r q i y) -
      (openBlockDistance r j:ℝ)/2| ≤ (openBlockDistance r j:ℝ)*ε + 80*((k:ℝ)+2) := by
  let d := openBlockDistance r j
  let e : Fin d → Fin (n+1) := probeSegment r j rfl
  let σ := probeSegmentSign r j
  let S (i : Fin d) := growingDensityPinnedMarginalScore k r q (e i) y
  let w := (k:ℝ)+2
  have hw' : 2≤w := by unfold w; simp
  have hσ : |σ|=1 := by unfold σ probeSegmentSign; split <;> simp
  have hσ' : σ*σ=1 := by unfold σ probeSegmentSign; split <;> simp
  have hpoint (i : Fin d) :
      |S i - σ/2| ≤ ε + (if pathBondDepth i < k+2 then 14 else 0) +
        (if pathBondDepth i < 1 then 20*w else 0) := by
    by_cases h0 : pathBondDepth i < 1
    · rw [ite_eq_left h0,ite_eq_left (show pathBondDepth i < k+2 by omega)]
      have h1 : |S i| ≤ 20+3*q*w :=
        abs_growingDensityPartialDeriv_log_pinnedMarginalPrefactor_le k r hδ hq hw y (e i)
      apply (abs_sub _ _).trans
      rw [abs_div,hσ]
      norm_num
      nlinarith only [hε,h1,hw',hq.2,hδ,mul_nonneg (show 0≤1-q by linarith [hq.2])
        (show 0≤w by linarith)]
    have hdep : 1 ≤ growingDensityPinBondDepth r (e i) :=
      (le_of_not_gt h0).trans (probeSegment_depth r j rfl i)
    have hl : (e i).succ ≠ r := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_succ] at hv
      unfold growingDensityPinBondDepth at hdep
      omega
    have hr : (e i).castSucc ≠ r := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_castSucc] at hv
      unfold growingDensityPinBondDepth at hdep
      omega
    rw [ite_eq_right h0,add_zero]
    change |S i - probeSegmentSign r j/2| ≤ _
    rw [← probe_massSlope_segment r j rfl i]
    by_cases h : pathBondDepth i < k+2
    · rw [ite_eq_left h]
      have h14 (b : Bool) := abs_growingDensityPinnedBranchLogScore_le (k+2) r b q hq.1 y (e i)
        (growingDensityPinnedTableBranchSum_pos (by omega) r b q δ D hq.1 hδ hq.2
          (by exact_mod_cast hw) hD y hy)
      exact (probe_marginal_score_off k r hδ hq hw _ hl hr y h14).trans (by linarith)
    · rw [ite_eq_right h,add_zero]
      exact probe_marginal_score_off k r hδ hq hw _ hl hr y
        (hs _ ((le_of_not_gt h).trans (probeSegment_depth r j rfl i)))
  rw [probeSegment_sum r j rfl]
  have he : σ*(∑ i,S i) - (d:ℝ)/2 = σ * ∑ i, (S i - σ/2) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    linear_combination (d:ℝ)/2 * hσ'
  change |σ*(∑ i,S i) - (d:ℝ)/2| ≤ _
  rw [he,abs_mul,hσ,one_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hpoint i).trans ?_)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have h1 := probe_shallow_sum d (k+2) (by norm_num : (0:ℝ)≤14)
  have h2 := probe_shallow_sum d 1 (by linarith : 0≤20*w)
  push_cast at h1 h2
  change _ ≤ (d:ℝ)*ε + 80*w
  unfold w at *
  linarith only [h1,h2,hw']

/-- After rescaling by p/(Wα), the error from the W boundary bonds
is O(1). Interior bonds contribute at most ε times the scaled distance. -/
theorem probe_marginal_line_tolerance (k : ℕ) (r j : Fin (n+2)) {q p δ ε : ℝ}
    (hε : 0 < ε) (hδ : 0<δ) (hq : q ∈ Icc 0 (1-δ)) (hp : |p|≤1)
    (hw : 12 ≤ δ*((k:ℝ)+2)) (y : Fin (n+1) → ℝ)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ i, k+2 ≤ growingDensityPinBondDepth r i → ∀ b,
      |growingDensityPinnedBranchLogScore (k+2) r b q
        (y+t • probeRatioShift r j ((k:ℝ)+2) q p) i| ≤ ε) :
    let w := (k:ℝ)+2
    let x := probeRatioShift r j w q p
    let τ := (openBlockDistance r j:ℝ) / probeRatioScale w q
    ∃ g : ℝ → ℝ, ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun s ↦ Real.log (growingDensityPinnedMarginalPrefactor k r q (y+s • x))) (g t) t ∧
        |g t - p*τ/2| ≤ τ*ε + 120/δ := by
  intro w x τ
  let d : ℝ := openBlockDistance r j
  have hw₀ : 0 < w := by unfold w; positivity
  obtain ⟨hs,hs',_⟩ := probeRatioScale_bounds hw₀ hδ hq
  let S (t : ℝ) (i : Fin (n+1)) := growingDensityPinnedMarginalScore k r q i (y+t • x)
  refine ⟨fun t ↦ ∑ i, x i * S t i,?_⟩
  intro t ht
  refine ⟨probe_line_deriv y x t (probe_marginal_log_diff k r hδ hq hw _),?_⟩
  let z := y+t • x
  let D := ∑ i, |z i|
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hY (i : Fin (n+1)) : |z i| ≤ D :=
    Finset.single_le_sum (f:=fun l ↦ |z l|) (fun l _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have he : (∑ i,x i*S t i) =
      p/probeRatioScale w q * ∑ i,probeRatioDirection r j i * S t i := by
    simp only [x,probeRatioShift,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
  dsimp only
  rw [he]
  let a := ∑ i,probeRatioDirection r j i * S t i
  have ha : |a-d/2| ≤ d*ε + 80*w :=
    probe_marginal_score_sum_tolerance k r j hε hδ hq hw hD z hY (h t ht)
  change |p/probeRatioScale w q*a - p*(d/probeRatioScale w q)/2| ≤ _
  rw [show p/probeRatioScale w q*a - p*(d/probeRatioScale w q)/2 =
    p/probeRatioScale w q*(a-d/2) by ring,abs_mul,abs_div,abs_of_pos hs]
  refine (mul_le_mul_of_nonneg_left ha (by positivity : 0≤|p|/probeRatioScale w q)).trans ?_
  rw [mul_add,show |p|/probeRatioScale w q*(d*ε)=|p| *(τ*ε) by unfold τ d; ring]
  have ht : 0 ≤ τ := div_nonneg (Nat.cast_nonneg _) hs.le
  apply add_le_add (mul_le_of_le_one_left (mul_nonneg ht hε.le) hp)
  rw [div_mul_eq_mul_div,div_le_div_iff₀ hs hδ]
  nlinarith only [hs',mul_le_mul_of_nonneg_right hp (mul_pos hw₀ hδ).le]

end NHBandPoisson

