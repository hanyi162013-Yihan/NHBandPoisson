module

public import NHBandPoisson.GibbsBondSums
public import NHBandPoisson.GibbsIncrementTail

/-! Uniform prefix-sum bound for the reference Gibbs profile on the ring. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure
open scoped BigOperators ENNReal

namespace NHBandPoisson

/-- Increment radius supplied by the centered-score bound. -/
noncomputable def gibbsIncrementRadius (δ W L u : ℝ) : ℝ :=
  1000 * (2 * L / W + Real.sqrt (28 * u / W)) / δ

theorem gibbsBondSumBound_le_univ {ℓ : ℕ} (s : Finset (Fin ℓ))
    {δ C W L r u : ℝ} (hW : 0 < W) (hL : 0 ≤ L) (hC : 0 ≤ C) (hu : 0 ≤ u) :
    gibbsBondSumBound s δ C W L r u ≤
      gibbsBondSumBound (Finset.univ : Finset (Fin ℓ)) δ C W L r u := by
  have hcard : (s.card : ℝ) ≤ (Finset.univ : Finset (Fin ℓ)).card := by
    exact_mod_cast Finset.card_le_card (Finset.subset_univ s)
  have hQ : (s.card : ℝ) / (2 * δ / 9) ^ 2 ≤
      ((Finset.univ : Finset (Fin ℓ)).card : ℝ) / (2 * δ / 9) ^ 2 :=
    div_le_div_of_nonneg_right hcard (sq_nonneg _)
  unfold gibbsBondSumBound
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hQ (by positivity))
  · apply Real.sqrt_le_sqrt
    gcongr

/-- Probability bound for a simultaneous prefix profile, including the
large-increment event in the error term. -/
theorem gibbs_prefix_maxTail_le {q δ C W L u : ℝ}
    (hq : 0 ≤ q) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hbulk : q ≤ 1 - δ)
    (hW : 0 < W) (hL : 0 ≤ L) (hC : 0 ≤ C) (hu : 0 ≤ u)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hsmall : 2 * (2 * L / W + Real.sqrt (28 * u / W)) ≤ 1 / 4)
    (hError : ∀ y : RingIncrements ℓ, (∀ i, |y.val i| ≤ gibbsIncrementRadius δ W L u) →
      ∀ i, |periodicScore q y.val i - flatScoreLinear q ℓ y.val i| ≤
        C * (gibbsIncrementRadius δ W L u) ^ 2)
    (μ : Measure (RingIncrements ℓ)) [IsAddRightInvariant μ]
    {H : RingIncrements ℓ → ℝ} (hH : Measurable H)
    (hLip : ∀ y z, H y - H z ≤ L * ∑ i, |y.val i - z.val i|) :
    (∫⁻ y in {y : RingIncrements ℓ | ∃ j,
      gibbsBondSumBound (Finset.univ : Finset (Fin ℓ)) δ C W L (gibbsIncrementRadius δ W L u) u <
        |∑ k ∈ prefixBonds j, y.val k|}, gibbsWeight q W H y ∂μ) ≤
      (2 * (ℓ : ℝ≥0∞)) * ENNReal.ofReal (2 * Real.exp (-u)) * ∫⁻ y, gibbsWeight q W H y ∂μ := by
  let R := gibbsIncrementRadius δ W L u
  let B := gibbsBondSumBound (Finset.univ : Finset (Fin ℓ)) δ C W L R u
  let F := gibbsWeight q W H
  let Z := ∫⁻ y, F y ∂μ
  let c := ENNReal.ofReal (2 * Real.exp (-u)) * Z
  let S : Set (RingIncrements ℓ) := {y | ∃ k, R < |y.val k|}
  let A (j : Fin ℓ) : Set (RingIncrements ℓ) :=
    {y | (∀ k, |y.val k| ≤ R) ∧ B < |∑ k ∈ prefixBonds j, y.val k|}
  have hS : (∫⁻ y in S, F y ∂μ) ≤ (ℓ : ℝ≥0∞) * c := by
    have h := gibbs_increment_maxTail_le hδ hq hbulk hW hL hℓ μ hH hLip hu hsmall
    simpa only [S, R, gibbsIncrementRadius, F, c, Z, mul_assoc] using h
  have hA (j : Fin ℓ) : (∫⁻ y in A j, F y ∂μ) ≤ c := by
    have h := gibbs_bondSumTail_le hq hδ hδ₁ hbulk hW hL hC hu (prefixBonds j) hError μ hH hLip
    refine le_trans (lintegral_mono_set ?_) h
    intro y hy
    refine ⟨hy.1, ?_⟩
    exact (gibbsBondSumBound_le_univ (prefixBonds j) hW hL hC hu).trans_lt hy.2
  have hsub : {y : RingIncrements ℓ | ∃ j, B < |∑ k ∈ prefixBonds j, y.val k|} ⊆
      S ∪ ⋃ j, A j := by
    rintro y ⟨j, hj⟩
    by_cases hy : y ∈ S
    · exact Or.inl hy
    · exact Or.inr (Set.mem_iUnion.2 ⟨j, fun k ↦ le_of_not_gt (fun hk ↦ hy ⟨k, hk⟩), hj⟩)
  change (∫⁻ y in {y : RingIncrements ℓ | ∃ j, B < |∑ k ∈ prefixBonds j, y.val k|}, F y ∂μ) ≤ _
  calc
    _ ≤ ∫⁻ y in S ∪ ⋃ j, A j, F y ∂μ := lintegral_mono_set hsub
    _ ≤ (∫⁻ y in S, F y ∂μ) + ∫⁻ y in ⋃ j, A j, F y ∂μ := lintegral_union_le F _ _
    _ ≤ (ℓ : ℝ≥0∞) * c + ∑' _j : Fin ℓ, c := add_le_add hS
      ((lintegral_iUnion_le A F).trans (ENNReal.tsum_le_tsum hA))
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [c, Z, F, two_mul, add_mul, mul_assoc]

end NHBandPoisson
