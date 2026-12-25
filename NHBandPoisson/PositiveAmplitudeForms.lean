module

public import NHBandPoisson.CenteredGramForms
public import NHBandPoisson.EmpiricalCovariance

/-! Positive Gram decomposition of the normalized amplitude form. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The evaluation vector of one log-mass coordinate with the spectral pin omitted. -/
def pinnedAmplitudeSiteBasis (b j c : I) : ℂ := if c = b then 0 else if j = c then 1 else 0

/-- A single neighbor draw in the spectral mean. -/
noncomputable def amplitudeDrawVector (b k : I) (z : ℂ) (j : I) : I → ℂ :=
  z • pinnedAmplitudeSiteBasis b j - (z • pinnedAmplitudeSiteBasis b k + Pi.single b 1)

private theorem weightedVectorMean_amplitudeBasis (b : I) (p : I → ℝ) :
    weightedVectorMean p (pinnedAmplitudeSiteBasis b) = fun j ↦ (pinnedAmplitudeShare b p j : ℂ) := by
  funext j
  by_cases hj : j = b
  · simp [weightedVectorMean, amplitudeMean, pinnedAmplitudeSiteBasis, pinnedAmplitudeShare, hj]
  · simp only [weightedVectorMean, amplitudeMean, pinnedAmplitudeSiteBasis, pinnedAmplitudeShare,
      hj, ite_false, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem weightedDifferenceMoment_amplitudeBasis (b : I) (p : I → ℝ) :
    let q (j : I) := (pinnedAmplitudeShare b p j : ℂ)
    weightedDifferenceMoment p (pinnedAmplitudeSiteBasis b) (-1) =
      Matrix.diagonal q - Matrix.vecMulVec q q := by
  dsimp only
  ext c l
  simp only [weightedDifferenceMoment, weightedVectorMean_amplitudeBasis, Matrix.add_apply, Matrix.sub_apply,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def,
    Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_one, Complex.conj_ofReal, neg_one_mul,
    ← sub_eq_add_neg, Matrix.diagonal_apply]
  congr 1
  have h (j : I) :
      (p j : ℂ) * (pinnedAmplitudeSiteBasis b j c * conj (pinnedAmplitudeSiteBasis b j l)) =
        if j = c ∧ c = l ∧ c ≠ b then (p j : ℂ) else 0 := by
    by_cases h₀ : c = b
    · simp [pinnedAmplitudeSiteBasis, h₀]
    · by_cases h₁ : j = c
      · subst j
        by_cases h₂ : c = l
        · subst l
          simp [pinnedAmplitudeSiteBasis, h₀]
        · by_cases hl : l = b <;> simp [pinnedAmplitudeSiteBasis, h₀, h₂, hl]
      · simp [pinnedAmplitudeSiteBasis, h₀, h₁]
  simp_rw [h]
  by_cases he : c = l
  · subst l
    by_cases hb : c = b <;> simp [hb, pinnedAmplitudeShare]
  · simp [he]

/-- At zero energy, the spectral mean has a fixed direction and the remaining
covariance is a sum over pairs of neighboring draws. -/
theorem amplitudeSiteMoment_zero_eq_gram (b k : I) (p : I → ℝ) (hp : ∑ i, p i = 1)
    (β : ℝ) :
    let u := pinnedAmplitudeSiteBasis b
    let v : I → ℂ := -Pi.single b 1
    amplitudeSiteMoment b k p β 0 =
      (∑ i, ∑ j, ((1 / 2 : ℝ) * p i * p j) • Matrix.vecMulVec (u i - u j) (star (u i - u j))) +
        β • Matrix.vecMulVec v (star v) := by
  dsimp only
  rw [← weightedDifferenceMoment_eq_pairwise p _ hp, weightedDifferenceMoment_amplitudeBasis]
  have hmean : amplitudeSiteMean b k p 0 = -(Pi.single b 1 : I → ℂ) := by
    funext i
    by_cases hi : i = b
    · subst i
      simp [amplitudeSiteMean]
    · simp [amplitudeSiteMean, hi, Pi.single_eq_of_ne]
  rw [amplitudeSiteMoment, hmean]

theorem weightedVectorMean_amplitudeDrawVector (b k : I) (p : I → ℝ)
    (hp : ∑ i, p i = 1) (z : ℂ) :
    weightedVectorMean p (amplitudeDrawVector b k z) = amplitudeSiteMean b k p z := by
  unfold amplitudeDrawVector
  rw [weightedVectorMean_sub_const p _ _ hp, weightedVectorMean_complex_smul,
    weightedVectorMean_amplitudeBasis]
  funext c
  by_cases h : c = b
  · subst c
    simp [pinnedAmplitudeSiteBasis, pinnedAmplitudeShare, amplitudeSiteMean]
  · simp [pinnedAmplitudeSiteBasis, pinnedAmplitudeShare, amplitudeSiteMean, h,
      mul_sub, eq_comm (a := c) (b := k)]

theorem weightedDifferenceMoment_amplitudeDrawVector (b k : I) (p : I → ℝ)
    (hp : ∑ i, p i = 1) (z : ℂ) :
    weightedDifferenceMoment p (amplitudeDrawVector b k z) (-1) =
      ‖z‖ ^ 2 • weightedDifferenceMoment p (pinnedAmplitudeSiteBasis b) (-1) := by
  unfold amplitudeDrawVector
  rw [weightedDifferenceMoment_sub_const p _ _ hp, weightedDifferenceMoment_complex_smul]

/-- Each amplitude row is a sum of Gram forms with coefficients of two
explicit shapes. The coefficient of the first shape is nonnegative when
the sample size dominates the spectral multiplier and the point is in the bulk. -/
theorem amplitudeSiteMoment_eq_positive_gram_sums
    (b k : I) (p : I → ℝ) (hp : ∑ i, p i = 1) (ν : ℝ) (z : ℂ) {d : ℕ} (hd : 0 < d) :
    let u := pinnedAmplitudeSiteBasis b
    let v := amplitudeDrawVector b k z
    amplitudeSiteMoment b k p (ν * p k) z =
      ((∑ j ∈ Finset.univ.erase k, p j) + (1 - ν * ‖z‖ ^ 2 / (d : ℝ)) * p k) •
        (∑ i, ∑ j, ((1 / 2 : ℝ) * p i * p j) • Matrix.vecMulVec (u i - u j) (star (u i - u j))) +
      (ν * p k) • (∑ f : Fin d → I, drawProductWeight p f •
        Matrix.vecMulVec (drawVectorAverage v f) (star (drawVectorAverage v f))) := by
  let u := pinnedAmplitudeSiteBasis b
  let v := amplitudeDrawVector b k z
  let C := weightedDifferenceMoment p u (-1)
  let w := weightedVectorMean p v
  let M := Matrix.vecMulVec w (star w)
  dsimp only
  change _ = _ • (∑ i, ∑ j, ((1 / 2 : ℝ) * p i * p j) • Matrix.vecMulVec (u i - u j) (star (u i - u j))) +
    (ν * p k) • (∑ f : Fin d → I, drawProductWeight p f •
      Matrix.vecMulVec (drawVectorAverage v f) (star (drawVectorAverage v f)))
  rw [← weightedDifferenceMoment_eq_pairwise p u hp, sum_drawVectorAverage_gram hd p hp v,
    show weightedDifferenceMoment p v (-1) = ‖z‖ ^ 2 • C from weightedDifferenceMoment_amplitudeDrawVector b k p hp z]
  have hw : amplitudeSiteMoment b k p (ν * p k) z = C + (ν * p k) • M := by
    unfold C M w u v
    rw [weightedDifferenceMoment_amplitudeBasis, weightedVectorMean_amplitudeDrawVector b k p hp]
    rfl
  rw [hw]
  change C + (ν * p k) • M =
    ((∑ j ∈ Finset.univ.erase k, p j) + (1 - ν * ‖z‖ ^ 2 / (d : ℝ)) * p k) • C +
      (ν * p k) • (M + (d : ℝ)⁻¹ • (‖z‖ ^ 2 • C))
  have hsmall : (∑ j ∈ Finset.univ.erase k, p j) = 1 - p k := by
    linarith only [Finset.sum_erase_add Finset.univ p (Finset.mem_univ k), hp]
  rw [hsmall]
  module

end NHBandPoisson
