module

public import NHBandPoisson.GibbsPrefixTail
public import NHBandPoisson.CumulativeIncrements

/-! Transfer a tail from a comparison Gibbs weight to the original weight. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

/-- A two-sided comparison on a set carrying at least half the reference mass
suffices to transfer any reference tail to the original weight. -/
theorem lintegral_tail_le_of_local_comparison {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {F G : X → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    {s A : Set X} (hs : MeasurableSet s) {a b c : ℝ≥0∞}
    (hFG : ∀ x, F x ≤ a * G x) (hGF : ∀ x ∈ s, G x ≤ b * F x)
    (hfin : (∫⁻ x, G x ∂μ) ≠ ∞)
    (hout : (∫⁻ x in sᶜ, G x ∂μ) ≤ (2 : ℝ≥0∞)⁻¹ * ∫⁻ x, G x ∂μ)
    (htail : (∫⁻ x in A, G x ∂μ) ≤ c * ∫⁻ x, G x ∂μ) :
    (∫⁻ x in A, F x ∂μ) ≤ 2 * a * b * c * ∫⁻ x, F x ∂μ := by
  let Z := ∫⁻ x, G x ∂μ
  let ZF := ∫⁻ x, F x ∂μ
  let half := (2 : ℝ≥0∞)⁻¹
  have h2 : 2 * half = 1 := ENNReal.mul_inv_cancel (by norm_num) (by simp)
  have hhalf : half + half = 1 := (two_mul half).symm.trans h2
  have hZ : (∫⁻ x in s, G x ∂μ) + ∫⁻ x in sᶜ, G x ∂μ = Z :=
    lintegral_add_compl G hs
  have hS : (∫⁻ x in s, G x ∂μ) ≤ b * ZF := by
    calc
      _ ≤ ∫⁻ x in s, b * F x ∂μ := setLIntegral_mono' hs hGF
      _ = b * ∫⁻ x in s, F x ∂μ := lintegral_const_mul _ hF
      _ ≤ b * ZF := mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le
  have hZ' : Z ≤ half * Z + b * ZF := by
    calc
      Z = (∫⁻ x in sᶜ, G x ∂μ) + ∫⁻ x in s, G x ∂μ := hZ.symm.trans (add_comm _ _)
      _ ≤ _ := add_le_add hout hS
  have hhalfZ : half * Z + half * Z = Z := by rw [← add_mul, hhalf, one_mul]
  have hhalfFin : half * Z ≠ ∞ := ENNReal.mul_ne_top (by simp [half]) hfin
  have hZle : half * Z ≤ b * ZF :=
    ENNReal.le_of_add_le_add_left hhalfFin (hhalfZ.le.trans hZ')
  have hZbound : Z ≤ 2 * (b * ZF) := by
    calc
      Z = 2 * (half * Z) := by rw [← mul_assoc, h2, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hZle zero_le
  calc
    _ ≤ ∫⁻ x in A, a * G x ∂μ := lintegral_mono hFG
    _ = a * ∫⁻ x in A, G x ∂μ := lintegral_const_mul _ hG
    _ ≤ a * (c * Z) := mul_le_mul_of_nonneg_left htail zero_le
    _ ≤ a * (c * (2 * (b * ZF))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZbound zero_le) zero_le
    _ = _ := by dsimp only [ZF]; ac_rfl

/-- A log-mass difference obtained by integrating the zero-sum increments. -/
noncomputable def ringLogMassDiff {ℓ : ℕ} (y : RingIncrements ℓ) (a b : Fin ℓ) : ℝ :=
  (∑ i ∈ prefixBonds a, y.val i) - ∑ i ∈ prefixBonds b, y.val i

theorem ringLogMassDiff_logMassIncrements {ℓ : ℕ} (x : Fin ℓ → ℝ) (y : RingIncrements ℓ)
    (h : y.val = logMassIncrements x) (a b : Fin ℓ) :
    ringLogMassDiff y a b = x a - x b := by
  unfold ringLogMassDiff
  rw [h, sum_prefixBonds_logMassIncrements, sum_prefixBonds_logMassIncrements]
  ring

/-- The prefix-sum bound controls the entire range of log block masses. -/
theorem gibbs_logMassRange_tail_le {q δ C W L u R : ℝ}
    (hq : 0 ≤ q) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hbulk : q ≤ 1 - δ)
    (hW : 0 < W) (hL : 0 ≤ L) (hC : 0 ≤ C) (hu : 0 ≤ u)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hsmall : 2 * (2 * L / W + Real.sqrt (28 * u / W)) ≤ 1 / 4)
    (hError : ∀ y : RingIncrements ℓ, (∀ i, |y.val i| ≤ gibbsIncrementRadius δ W L u) →
      ∀ i, |periodicScore q y.val i - flatScoreLinear q ℓ y.val i| ≤
        C * (gibbsIncrementRadius δ W L u) ^ 2)
    (hR : 2 * gibbsBondSumBound (Finset.univ : Finset (Fin ℓ)) δ C W L
      (gibbsIncrementRadius δ W L u) u ≤ R)
    (μ : Measure (RingIncrements ℓ)) [Measure.IsAddRightInvariant μ]
    {H : RingIncrements ℓ → ℝ} (hH : Measurable H)
    (hLip : ∀ y z, H y - H z ≤ L * ∑ i, |y.val i - z.val i|) :
    (∫⁻ y in {y : RingIncrements ℓ | ∃ a b, R < ringLogMassDiff y a b}, gibbsWeight q W H y ∂μ) ≤
      (2 * (ℓ : ℝ≥0∞)) * ENNReal.ofReal (2 * Real.exp (-u)) * ∫⁻ y, gibbsWeight q W H y ∂μ := by
  refine (lintegral_mono_set ?_).trans
    (gibbs_prefix_maxTail_le hq hδ hδ₁ hbulk hW hL hC hu hℓ hsmall hError μ hH hLip)
  rintro y ⟨a, b, hab⟩
  by_contra! hn
  change ¬ ∃ j, gibbsBondSumBound Finset.univ δ C W L (gibbsIncrementRadius δ W L u) u <
    |∑ k ∈ prefixBonds j, y.val k| at hn
  push Not at hn
  have h := (le_abs_self (ringLogMassDiff y a b)).trans
    (abs_sub_le (∑ i ∈ prefixBonds a, y.val i) 0 (∑ i ∈ prefixBonds b, y.val i))
  rw [sub_zero, zero_sub, abs_neg] at h
  linarith only [h, hR, hab, hn a, hn b]

end NHBandPoisson
