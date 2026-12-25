module

public import NHBandPoisson.AmplitudeDegreeBounds
public import NHBandPoisson.HomogeneousAmplitudeMixture
public import NHBandPoisson.DeterminantGramMixtures
public import NHBandPoisson.ActualPrefactorComparison

/-! A common positive numerator for the marked block-mass density. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

variable {W n : ℕ}

/-- The raw masses offered to a block's row constraint, with zero outside
its neighborhood. -/
noncomputable def supportedProfileMass (k : Fin (n + 1)) (x : Fin n → ℝ) (j : Fin (n + 1)) : ℝ :=
  if Adjacent k j then pinnedProfileMass x j else 0

theorem pinnedProfileMass_logConvex (j : Fin (n + 1)) :
    NonnegativeMidpointLogConvex (fun x : Fin n → ℝ ↦ pinnedProfileMass x j) := by
  revert j
  apply Fin.cases
  · exact NonnegativeMidpointLogConvex.const (by norm_num : (0 : ℝ) ≤ 1)
  · intro j
    constructor
    · exact fun x ↦ (Real.exp_pos (x j)).le
    · intro x h
      change Real.exp (x j) ^ 2 ≤ Real.exp (x j + h j) * Real.exp (x j - h j)
      rw [pow_two, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)

theorem supportedProfileMass_logConvex (k j : Fin (n + 1)) :
    NonnegativeMidpointLogConvex (fun x : Fin n → ℝ ↦ supportedProfileMass k x j) := by
  by_cases h : Adjacent k j
  · simpa only [supportedProfileMass, h, ite_true] using pinnedProfileMass_logConvex j
  · simpa only [supportedProfileMass, h, ite_false] using
      (NonnegativeMidpointLogConvex.const (E := Fin n → ℝ) (le_refl (0 : ℝ)))

theorem alignedRowMass_logConvex (a : Fin W) (k : Fin (n + 1)) :
    NonnegativeMidpointLogConvex (fun x : Fin n → ℝ ↦ alignedRowMass a (pinnedProfileMass x) (k, a)) := by
  have h : (fun x : Fin n → ℝ ↦ alignedRowMass a (pinnedProfileMass x) (k, a)) =
      fun x ↦ ∑ j, supportedProfileMass k x j := by
    funext x
    exact alignedRowMass_eq_supportedMass a _ (fun j ↦ (pinnedProfileMass_pos x j).le) (k, a)
  rw [h]
  exact NonnegativeMidpointLogConvex.sum _ _ fun i _ ↦ supportedProfileMass_logConvex k i

/-- The mass-polynomial row before the division by the neighborhood mass. -/
noncomputable def alignedAmplitudeGramNumerator (a : Fin W) (c : AlignedMinorChoice a n)
    (z : ℂ) (x : Fin n → ℝ) (i : Fin (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  let k := amplitudeChoiceBlock a c i
  let d := amplitudeDrawSize c.1.val k
  rowGramMixture (T := AmplitudeGramTerm (Fin (n + 1)) d)
    (amplitudeGramWeight k (alignedAmplitudeMultiplier c.1.val k) z (supportedProfileMass k x))
    (amplitudeGramVector 0 k z)

theorem scaled_alignedAmplitudeMoment_eq_gramNumerator
    (a : Fin W) (c : AlignedMinorChoice a n) (z : ℂ) (x : Fin n → ℝ) (i : Fin (n + 1)) :
    let k := amplitudeChoiceBlock a c i
    let μ := pinnedProfileMass x
    let S := alignedRowMass a μ (k, a)
    let d := amplitudeDrawSize c.1.val k
    alignedAmplitudeScale a μ k • normalizedAlignedAmplitudeMoment 0 a z μ c.1.val k =
      (entryVariance W * (S ^ d)⁻¹) • alignedAmplitudeGramNumerator a c z x i := by
  let k := amplitudeChoiceBlock a c i
  let μ := pinnedProfileMass x
  let S := alignedRowMass a μ (k, a)
  let d := amplitudeDrawSize c.1.val k
  let p := alignedRowShare a μ (k, a)
  let ν := alignedAmplitudeMultiplier c.1.val k
  have hS : 0 < S := alignedRowMass_pos a μ (pinnedProfileMass_pos x) (k, a)
  have hd : 2 ≤ d := (by decide : 2 ≤ 3).trans (three_le_amplitudeDrawSize a c.1.property k)
  have hp : p = fun j ↦ S⁻¹ * supportedProfileMass k x j := by
    funext j
    by_cases h : Adjacent k j
    · simp [p, S, μ, alignedRowShare, supportedProfileMass, h, div_eq_mul_inv, mul_comm]
    · simp [p, alignedRowShare, supportedProfileMass, h]
  have hN : normalizedAlignedAmplitudeMoment 0 a z μ c.1.val k =
      (S ^ (d + 1))⁻¹ • alignedAmplitudeGramNumerator a c z x i := by
    change amplitudeSiteMoment 0 k p (ν * p k) z = _
    rw [amplitudeSiteMoment_eq_homogeneousGramSum hd 0 k ν z p (sum_alignedRowShare a μ (pinnedProfileMass_pos x) _)]
    rw [hp]
    change _ = (S ^ (d + 1))⁻¹ • rowGramMixture
      (T := AmplitudeGramTerm (Fin (n + 1)) d) (amplitudeGramWeight k ν z (supportedProfileMass k x))
      (amplitudeGramVector 0 k z)
    simp only [rowGramMixture, amplitudeGramWeight_smul hd, inv_pow, Finset.smul_sum, smul_smul]
  change (entryVariance W * S) • normalizedAlignedAmplitudeMoment 0 a z μ c.1.val k = _
  rw [hN, smul_smul]
  congr 1
  rw [pow_succ, mul_inv_rev]
  rw [mul_assoc, ← mul_assoc S, mul_inv_cancel₀ hS.ne', one_mul]

theorem alignedAmplitudeGramNumerator_moment_logConvex
    (a : Fin W) (c : AlignedMinorChoice a n) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    NonnegativeMidpointLogConvex (fun x : Fin n → ℝ ↦
      (determinantMoment (alignedAmplitudeGramNumerator a c z x)).re) := by
  apply determinantMoment_gramMixtures_logConvex
  intro i t
  let k := amplitudeChoiceBlock a c i
  have hd' : 0 < amplitudeDrawSize c.1.val k :=
    (by decide : 0 < 3).trans_le (three_le_amplitudeDrawSize a c.1.property k)
  exact amplitudeGramWeight_logConvex hd' k (alignedAmplitudeMultiplier c.1.val k)
    (by linarith only [three_le_alignedAmplitudeMultiplier a c.1.property k])
    (alignedAmplitudeMultiplier_le_drawSize c.1.val k) z hz (supportedProfileMass k)
    (supportedProfileMass_logConvex k) t

private theorem re_determinantMoment_scaleRows_real
    (d : Fin (n + 1) → ℝ) (M : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    (determinantMoment (fun i ↦ d i • M i)).re = (∏ i, d i) * (determinantMoment M).re := by
  simp only [← Complex.coe_smul, determinantMoment_scaleRows, ← Complex.ofReal_prod, Complex.re_ofReal_mul]

/-- The positive numerator obtained by using denominator exponent `5W`
at every block. -/
noncomputable def alignedMinorMassNumerator (a : Fin W) (z : ℂ) (x : Fin n → ℝ) : ℝ :=
  (∏ k, alignedRowMass a (pinnedProfileMass x) (k, a) ^ (5 * W)) *
    (alignedMinorExpansion 0 a z (pinnedProfileMass x)).re

theorem alignedMinorMassNumerator_eq_sum (a : Fin W) (z : ℂ) (x : Fin n → ℝ) :
    alignedMinorMassNumerator a z x =
      ∑ c : AlignedMinorChoice a n, (alignedChoiceWeight a c z * entryVariance W ^ (n + 1)) *
        (determinantMoment (alignedAmplitudeGramNumerator a c z x)).re *
        ∏ k, alignedRowMass a (pinnedProfileMass x) (k, a) ^ (5 * W - amplitudeChoiceDegree a c k) := by
  let μ := pinnedProfileMass x
  let S (k : Fin (n + 1)) := alignedRowMass a μ (k, a)
  let τ := entryVariance W
  unfold alignedMinorMassNumerator
  rw [re_alignedMinorExpansion_eq_sum_choices _ _ _ _ (pinnedProfileMass_pos x) rfl, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  let b := amplitudeChoiceBlock a c
  let d := amplitudeDrawSize c.1.val
  let M (i : Fin (n + 1)) := normalizedAlignedAmplitudeMoment 0 a z μ c.1.val (b i)
  let N := alignedAmplitudeGramNumerator a c z x
  let w := alignedChoiceWeight a c z
  have hmain : amplitudeChoiceScale a c μ * (determinantMoment M).re =
      (∏ i, τ * (S (b i) ^ d (b i))⁻¹) * (determinantMoment N).re := by
    unfold amplitudeChoiceScale
    rw [← re_determinantMoment_scaleRows_real (fun i ↦ alignedAmplitudeScale a μ (b i)) M,
      ← re_determinantMoment_scaleRows_real (fun i ↦ τ * (S (b i) ^ d (b i))⁻¹) N]
    congr 2
    funext i
    exact scaled_alignedAmplitudeMoment_eq_gramNumerator a c z x i
  have hp : (∏ i, τ * (S (b i) ^ d (b i))⁻¹) =
      τ ^ (n + 1) * (∏ k, S k ^ amplitudeChoiceDegree a c k)⁻¹ := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_inv_distrib]
    congr 2
    rw [← Fintype.prod_fiberwise b (fun i ↦ S (b i) ^ d (b i))]
    apply Finset.prod_congr rfl
    intro k _
    have hk (i : {i : Fin (n + 1) // b i = k}) : S (b i.val) ^ d (b i.val) = S k ^ d k := by
      rw [i.property]
    simp only [hk, Finset.prod_const, Finset.card_univ, ← pow_mul]
    rfl
  have hclear : (∏ k, S k ^ (5 * W)) * (∏ k, S k ^ amplitudeChoiceDegree a c k)⁻¹ =
      ∏ k, S k ^ (5 * W - amplitudeChoiceDegree a c k) := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    have h := amplitudeChoiceDegree_le a c k
    have hS := (alignedRowMass_pos a μ (pinnedProfileMass_pos x) (k, a)).ne'
    conv_lhs => rw [show 5 * W = (5 * W - amplitudeChoiceDegree a c k) + amplitudeChoiceDegree a c k
      from (Nat.sub_add_cancel h).symm, pow_add]
    rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hS), mul_one]
  change (∏ k, S k ^ (5 * W)) * (w * amplitudeChoiceScale a c μ * (determinantMoment M).re) =
    (w * τ ^ (n + 1)) * (determinantMoment N).re * ∏ k, S k ^ (5 * W - amplitudeChoiceDegree a c k)
  rw [mul_assoc w, hmain, hp]
  rw [← hclear]
  ring

/-- The normalized numerator of the actual Jacobian density is log-convex
along every pinned log-mass line. -/
theorem alignedMinorMassNumerator_logConvex (a : Fin W) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    NonnegativeMidpointLogConvex (alignedMinorMassNumerator a z (n := n)) := by
  simp_rw [show alignedMinorMassNumerator a z (n := n) = _ from
    funext (alignedMinorMassNumerator_eq_sum a z)]
  apply NonnegativeMidpointLogConvex.sum
  intro c _
  exact ((NonnegativeMidpointLogConvex.const
    (mul_nonneg (alignedChoiceWeight_nonneg a c z) (pow_nonneg (entryVariance_nonneg W) _))).mul
    (alignedAmplitudeGramNumerator_moment_logConvex a c z hz)).mul
    (NonnegativeMidpointLogConvex.prod _ _ fun k _ ↦
      (alignedRowMass_logConvex a k).pow (5 * W - amplitudeChoiceDegree a c k))

end NHBandPoisson
