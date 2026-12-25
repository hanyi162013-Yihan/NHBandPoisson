module

public import NHBandPoisson.ScoreArcDirections
public import NHBandPoisson.ScoreLinearization

/-! Concentration of a sum of increments on the small-increment cube. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure
open scoped BigOperators ENNReal

namespace NHBandPoisson

/-- Deviation bound obtained by testing a set of bonds against the inverse flat Hessian. -/
noncomputable def gibbsBondSumBound {ℓ : ℕ} (s : Finset (Fin ℓ))
    (δ C W L r u : ℝ) : ℝ :=
  let Q := (s.card : ℝ) / (2 * δ / 9) ^ 2
  let P := Real.sqrt ((ℓ : ℝ) * Q)
  (C * r ^ 2 + L / W) * P + Real.sqrt (28 * Q * u / W)

/-- On a small-increment cube, the score tail controls a sum over a prescribed set
of bonds, with an explicit quadratic error from linearizing the scores. -/
theorem gibbs_bondSumTail_le {q δ C W L r u : ℝ}
    (hq : 0 ≤ q) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hbulk : q ≤ 1 - δ)
    (hW : 0 < W) (hL : 0 ≤ L) (hC : 0 ≤ C) (hu : 0 ≤ u)
    {ℓ : ℕ} (s : Finset (Fin ℓ))
    (hError : ∀ y : RingIncrements ℓ, (∀ i, |y.val i| ≤ r) →
      ∀ i, |periodicScore q y.val i - flatScoreLinear q ℓ y.val i| ≤ C * r ^ 2)
    (μ : Measure (RingIncrements ℓ)) [IsAddRightInvariant μ]
    {H : RingIncrements ℓ → ℝ} (hH : Measurable H)
    (hLip : ∀ y z, H y - H z ≤ L * ∑ i, |y.val i - z.val i|) :
    (∫⁻ y in {y : RingIncrements ℓ | (∀ i, |y.val i| ≤ r) ∧
      gibbsBondSumBound s δ C W L r u < |∑ j ∈ s, y.val j|}, gibbsWeight q W H y ∂μ) ≤
      ENNReal.ofReal (2 * Real.exp (-u)) * ∫⁻ y, gibbsWeight q W H y ∂μ := by
  obtain ⟨v, hv, hnorm⟩ := exists_flatScoreDirection_for_sum hq hδ hδ₁ hbulk s
  let Q : ℝ := (s.card : ℝ) / (2 * δ / 9) ^ 2
  let P : ℝ := Real.sqrt ((ℓ : ℝ) * Q)
  let V : ℝ := ∑ i, v.val i ^ 2
  let B := gibbsBondSumBound s δ C W L r u
  have hV₀ : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hVQ : V ≤ Q := hnorm
  have hP₀ : 0 ≤ P := Real.sqrt_nonneg _
  have hP : (∑ i, |v.val i|) ≤ P :=
    (sum_abs_direction_le v).trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hVQ (by positivity)))
  have hQ₀ : 0 ≤ Q := hV₀.trans hVQ
  have hR : 0 ≤ C * r ^ 2 := mul_nonneg hC (sq_nonneg _)
  have hB : 0 ≤ B := by
    change 0 ≤ (C * r ^ 2 + L / W) * P + Real.sqrt (28 * Q * u / W)
    positivity
  have hTail : L * (∑ i, |v.val i|) / W + Real.sqrt (28 * V * u / W) + C * r ^ 2 * P ≤ B := by
    have h₁ : L * (∑ i, |v.val i|) / W ≤ L / W * P := by
      rw [mul_comm (L / W), ← mul_div_assoc, mul_comm P L]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hP hL) hW.le
    have h₂ : Real.sqrt (28 * V * u / W) ≤ Real.sqrt (28 * Q * u / W) := by
      apply Real.sqrt_le_sqrt
      gcongr
    change _ ≤ (C * r ^ 2 + L / W) * P + Real.sqrt (28 * Q * u / W)
    rw [add_mul]
    linarith only [h₁, h₂]
  let A : Set (RingIncrements ℓ) :=
    {y | (∀ i, |y.val i| ≤ r) ∧ B < |∑ j ∈ s, y.val j|}
  change (∫⁻ y in A, gibbsWeight q W H y ∂μ) ≤ _
  by_cases hV : V = 0
  · have hzero (i : Fin ℓ) : v.val i = 0 := by
      have hh := Finset.single_le_sum (f := fun j ↦ v.val j ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      change v.val i ^ 2 ≤ V at hh
      rw [hV] at hh
      nlinarith only [hh]
    have hA : A = ∅ := Set.eq_empty_iff_forall_notMem.2 fun y hy ↦ by
      have he : ∑ j ∈ s, y.val j = 0 := by rw [← hv y]; simp [hzero]
      have hh : B < |∑ j ∈ s, y.val j| := hy.2
      rw [he, abs_zero] at hh
      exact (not_lt_of_ge hB) hh
    simp [hA]
  · have hVp : 0 < V := lt_of_le_of_ne hV₀ (Ne.symm hV)
    have hprob := gibbs_score_absTail_le hq (by linarith) hW μ hH hLip v hVp hu
    refine le_trans (lintegral_mono_set ?_) hprob
    intro y hy
    have hg : scoreAlong q v y - (∑ j ∈ s, y.val j) =
        ∑ i, v.val i * (periodicScore q y.val i - flatScoreLinear q ℓ y.val i) := by
      rw [← hv y, scoreAlong, ← Finset.sum_sub_distrib]
      simp only [mul_sub]
    have hErr : |scoreAlong q v y - (∑ j ∈ s, y.val j)| ≤ C * r ^ 2 * P := by
      rw [hg]
      calc
        _ ≤ ∑ i, |v.val i * (periodicScore q y.val i - flatScoreLinear q ℓ y.val i)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, |v.val i| * (C * r ^ 2) := by
          simp only [abs_mul]
          exact Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hError y hy.1 i) (abs_nonneg _)
        _ ≤ _ := by
          rw [← Finset.sum_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left hP hR
    have hsum : |∑ j ∈ s, y.val j| ≤ |scoreAlong q v y| + C * r ^ 2 * P := by
      have h := abs_sub_le (∑ j ∈ s, y.val j) (scoreAlong q v y) (0 : ℝ)
      simp only [sub_zero] at h
      rw [abs_sub_comm (∑ j ∈ s, y.val j) (scoreAlong q v y)] at h
      linarith only [h, hErr]
    have hbad : B < |∑ j ∈ s, y.val j| := hy.2
    change L * (∑ i, |v.val i|) / W + Real.sqrt (28 * V * u / W) < |scoreAlong q v y|
    linarith only [hbad, hsum, hTail]

end NHBandPoisson
