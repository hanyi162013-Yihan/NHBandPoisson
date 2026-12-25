module

public import NHBandPoisson.PoissonPrefactorSegment

/-! The deterministic implication in Appendix B.7 and Section 4.1 from
two local table estimates to the integrated logarithmic derivative. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

theorem probeRatioProfile_envelope (hw : 2≤W) (hn : 0<n) (hn' : n+1≤W^2)
    (he : openPathLogCubeCutoff W = Real.sqrt (144*Real.log W))
    (hg : 24 * probeIncrementScale W ≤ 1/4)
    {δ q p u t : ℝ} (hδ : 0<δ) (hq : q ∈ Icc 0 (1-δ)) (hp : |p|≤1)
    (hu : u ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (r j : Fin (n+1)) {y : Fin n → ℝ} (hy : ProbeScoreSmall W r q u y)
    (i : Fin n) :
    |(y+t • probeRatioShift r j W q p) i| ≤
      24002/δ * probeIncrementScale W + Real.log 20 * probeLayerDecay δ ^ growingDensityPinBondDepth r i := by
  have h₁ := probeScoreLevel_le hw hn hn' he
  have h₂ : 0 ≤ probeScoreLevel W n := by unfold probeScoreLevel; positivity
  have h₃ := growingDensityPin_increment_le_of_scores r y hδ hq hu h₂ (h₁.trans hg) hy i
  have h₄ := probeRatioShift_bound (by omega : 1≤W) hδ hq hp ht r j i
  have hτ := probeLayerDecay_bounds hδ
  have hl : 0 ≤ Real.log 20 := Real.log_nonneg (by norm_num)
  have hg' : 0 ≤ probeIncrementScale W := by linarith
  have hl' : 0 ≤ Real.log 20 * probeLayerDecay δ ^ growingDensityPinBondDepth r i :=
    mul_nonneg hl (pow_nonneg hτ.1 _)
  have hb : |y i| ≤ (1000/δ)*(24*probeIncrementScale W) +
      Real.log 20 * probeLayerDecay δ ^ growingDensityPinBondDepth r i := by
    refine h₃.trans (max_le ?_ ?_)
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left h₁ (by positivity)) hl'
    · exact le_add_of_nonneg_of_le (by positivity) le_rfl
  exact (abs_add_le _ _).trans ((add_le_add hb h₄).trans_eq (by ring))


def ProbeFlatTableScore : Prop :=
  ∀ δ : ℝ, 0<δ → δ<1 → ∀ᶠ W : ℕ in atTop,
    ∀ n : ℕ, W ≤ n+1 → n+1 ≤ W^2 → ∀ q ∈ Icc (0:ℝ) (1-δ),
    ∀ r : Fin (n+1), ∀ y : Fin n → ℝ,
      (∀ i, |y i| ≤ 24002/δ * probeIncrementScale W +
        Real.log 20 * probeLayerDecay δ ^ growingDensityPinBondDepth r i) →
      ∀ i, W ≤ growingDensityPinBondDepth r i → ∀ b,
        |growingDensityPinnedBranchLogScore W r b q y i| ≤ 1/32

theorem probe_prefactor_displacement {w q p δ d a : ℝ} (hw : 0<w) (hδ : 0<δ)
    (hq : q ∈ Icc 0 (1-δ)) (hp : |p|≤1) (h : |a-d/2| ≤ d/32+80*w) :
    |p/probeRatioScale w q*a - p*(d/probeRatioScale w q)/2| ≤
      |p| *(d/probeRatioScale w q)/32+120/δ := by
  obtain ⟨hs,hs',_⟩ := probeRatioScale_bounds hw hδ hq
  rw [show p/probeRatioScale w q*a - p*(d/probeRatioScale w q)/2 =
    p/probeRatioScale w q*(a-d/2) by ring,abs_mul,abs_div,abs_of_pos hs]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0≤|p|/probeRatioScale w q)).trans ?_
  rw [mul_add,show |p|/probeRatioScale w q*(d/32)=|p| *(d/probeRatioScale w q)/32 by ring]
  apply add_le_add le_rfl
  rw [div_mul_eq_mul_div,div_le_div_iff₀ hs hδ]
  nlinarith only [hs',mul_le_mul_of_nonneg_right hp (mul_pos hw hδ).le]

theorem probe_prefactor_slope_of_flat (k : ℕ) (r j : Fin (n+2)) {q p δ : ℝ}
    (hδ : 0<δ) (hq : q ∈ Icc 0 (1-δ)) (hp : |p|≤1)
    (hw : 12 ≤ δ*((k:ℝ)+2)) (y : Fin (n+1) → ℝ)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ i, k+2 ≤ growingDensityPinBondDepth r i → ∀ b,
      |growingDensityPinnedBranchLogScore (k+2) r b q
        (y+t • probeRatioShift r j ((k:ℝ)+2) q p) i| ≤ 1/32) :
    ProbePrefactorSlope k r j q p (120/δ) y := by
  let w := (k:ℝ)+2
  let x := probeRatioShift r j w q p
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
  exact probe_prefactor_displacement (by unfold w; positivity) hδ hq hp
    (probe_marginal_score_sum k r j hδ hq hw hD z hY (h t ht))

theorem poissonRatioPrefactor_of_flatTableScore (hs : ProbeFlatTableScore) :
    PoissonRatioPrefactorBound := by
  intro δ hδ hδ'
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hs δ hδ hδ')
  obtain ⟨M,hM⟩ := eventually_probeIncrementScale δ
  refine ⟨120/δ,by positivity,max N (max M ⌈12/δ⌉₊),?_⟩
  intro k n hW hn hn' q hq r j u hu y hy
  cases n with
  | zero => omega
  | succ n =>
    have hw : 12 ≤ δ*((k:ℝ)+2) := by
      have h1 := (Nat.le_ceil (12/δ)).trans
        (Nat.cast_le.mpr (show ⌈12/δ⌉₊ ≤ k+2 by omega))
      rw [mul_comm]
      apply (div_le_iff₀ hδ).mp
      simpa using h1
    obtain ⟨h₂,he,hg,_⟩ := hM (k+2) (by omega)
    have h (p : ℝ) (hp : |p|≤1) : ProbePrefactorSlope k r j q p (120/δ) y := by
      refine probe_prefactor_slope_of_flat k r j hδ hq hp hw y ?_
      intro t ht
      have hY := probeRatioProfile_envelope h₂ (by omega) hn' he hg hδ hq hp hu ht r j hy
      have hF := hN (k+2) (by omega) (n+1) hn hn' q hq r _ hY
      simpa only [Nat.cast_add,Nat.cast_ofNat] using hF
    exact ⟨h _ (by norm_num),fun _ ↦ h _ (by norm_num)⟩

end NHBandPoisson

