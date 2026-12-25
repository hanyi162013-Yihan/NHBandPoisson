module

public import NHBandPoisson.CyclicGaussianInnovationBounds
public import NHBandPoisson.RankOnePrecisionInnovation

/-! Unit-scale centered ring increments have a Gaussian matrix
representation with uniform absolute row and column bounds. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix BigOperators

namespace NHBandPoisson

def ringCenterMatrix (ℓ : ℕ) : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  1 - (ℓ : ℝ)⁻¹ • Matrix.vecMulVec (1 : Fin ℓ → ℝ) (1 : Fin ℓ → ℝ)

theorem transpose_ringCenterMatrix (ℓ : ℕ) : (ringCenterMatrix ℓ)ᵀ = ringCenterMatrix ℓ := by
  unfold ringCenterMatrix
  rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, transpose_vecMulVec_self_real]

theorem ringCenterMatrix_mulVec {ℓ : ℕ} (x : Fin ℓ → ℝ) :
    ringCenterMatrix ℓ *ᵥ x = quadraticRingCenteredIncrement (WithLp.toLp 2 x) := by
  rw [ringCenterMatrix, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, op_smul_eq_mul, one_mul,
    quadraticRingCenteredIncrement, one_dotProduct]
  rw [div_eq_mul_inv, mul_comm ((ℓ : ℝ)⁻¹)]

theorem sum_abs_ringCenterMatrix_mulVec_le {ℓ : ℕ} (hℓ : 0 < ℓ) (x : Fin ℓ → ℝ) :
    (∑ i, |(ringCenterMatrix ℓ *ᵥ x) i|) ≤ 2 * ∑ i, |x i| := by
  rw [ringCenterMatrix_mulVec]
  exact sum_abs_quadraticRingCenteredIncrement_le hℓ (WithLp.toLp 2 x)

def scaledCenteredRingIncrement (k : ℕ) (W : ℝ) (x : EuclideanSpace ℝ (Fin (k + 1))) :
    RingIncrements (k + 1) :=
  (Real.sqrt W)⁻¹ • ((addRingMeanEquiv k).symm x).1

theorem continuous_scaledCenteredRingIncrement (k : ℕ) (W : ℝ) :
    Continuous (scaledCenteredRingIncrement k W) :=
  (continuous_fst.comp (addRingMeanEquiv k).symm.continuous).const_smul (Real.sqrt W)⁻¹

theorem exists_quadraticRingGaussianIncrementLaw_centered_innovation_of_bulk {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ K > (0 : ℝ), ∀ {q : ℝ}, 0 ≤ q → q ≤ 1 - δ → ∀ k : ℕ, ∃ A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ,
      (∀ x, (∑ i, |(A *ᵥ x) i|) ≤ K * ∑ i, |x i|) ∧
      (∀ x, (∑ i, |(Aᵀ *ᵥ x) i|) ≤ K * ∑ i, |x i|) ∧
      (∀ x, (∑ i, (A *ᵥ x) i) = 0) ∧
      ∀ {W : ℝ}, 0 < W →
        (quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements (k + 1))) =
          ((stdGaussian (EuclideanSpace ℝ (Fin (k + 1)))).map (rectangularEuclideanLinear A)).map
            (scaledCenteredRingIncrement k W) := by
  obtain ⟨K, hK, hInn⟩ := exists_flatScorePrecision_inverse_innovation_of_bulk hδ hδ'
  refine ⟨2 * K, by positivity, ?_⟩
  intro q hq hBulk k
  let ℓ := k + 1
  obtain ⟨A, hCov, hCol, hRow⟩ := hInn hq hBulk ℓ
  let B := ringCenterMatrix ℓ * A
  have hZero (x : Fin ℓ → ℝ) : (∑ i, (B *ᵥ x) i) = 0 := by
    unfold B
    rw [← Matrix.mulVec_mulVec, ringCenterMatrix_mulVec]
    exact sum_quadraticRingCenteredIncrement _
  refine ⟨B, ?_, ?_, hZero, ?_⟩
  · intro x
    unfold B
    rw [← Matrix.mulVec_mulVec]
    exact ((sum_abs_ringCenterMatrix_mulVec_le (Nat.zero_lt_succ k) _).trans
      (mul_le_mul_of_nonneg_left (hCol x) (by norm_num))).trans_eq (by ring)
  · intro x
    unfold B
    rw [Matrix.transpose_mul, transpose_ringCenterMatrix, ← Matrix.mulVec_mulVec]
    exact ((hRow _).trans (mul_le_mul_of_nonneg_left
      (sum_abs_ringCenterMatrix_mulVec_le (Nat.zero_lt_succ k) x) hK.le)).trans_eq (by ring)
  intro W hW
  let E := EuclideanSpace ℝ (Fin ℓ)
  let s := (Real.sqrt W)⁻¹
  let M := s • A
  let R (x : E) := ((addRingMeanEquiv k).symm x).1
  let ν := stdGaussian E
  have hs : s * s = W⁻¹ := by rw [← pow_two]; unfold s; rw [inv_pow, Real.sq_sqrt hW.le]
  have hM : M * Mᴴ = W⁻¹ • (flatScorePrecision q ℓ)⁻¹ := by
    change (s • A) * (s • A)ᵀ = _
    rw [Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hs, hCov]
  have hG : ν.map (rectangularEuclideanLinear M) = quadraticRingReferenceGaussian q W ℓ := by
    rw [map_stdGaussian_rectangularEuclideanLinear, hM]
    rfl
  have hR : Measurable R := (continuous_fst.comp (addRingMeanEquiv k).symm.continuous).measurable
  have hS := (continuous_scaledCenteredRingIncrement k W).measurable
  change (quadraticRingReferenceGaussian q W ℓ).map R =
    (ν.map (rectangularEuclideanLinear B)).map (scaledCenteredRingIncrement k W)
  rw [← hG, Measure.map_map hR (rectangularEuclideanLinear M).continuous.measurable,
    Measure.map_map hS (rectangularEuclideanLinear B).continuous.measurable]
  congr 1
  funext x
  apply Subtype.ext
  funext i
  have hA (j : Fin ℓ) : rectangularEuclideanLinear M x j = s * (A *ᵥ x.ofLp) j := by
    unfold M
    rw [rectangularEuclideanLinear_apply, Matrix.smul_mulVec]
    rfl
  have hB (j : Fin ℓ) : rectangularEuclideanLinear B x j =
      (A *ᵥ x.ofLp) j - (∑ t, (A *ᵥ x.ofLp) t) / (ℓ : ℝ) := by
    unfold B
    rw [rectangularEuclideanLinear_apply, ← Matrix.mulVec_mulVec, ringCenterMatrix_mulVec]
    rfl
  have hZ : (∑ j, rectangularEuclideanLinear B x j) = 0 := hZero x.ofLp
  change (R (rectangularEuclideanLinear M x)).val i =
    s * (R (rectangularEuclideanLinear B x)).val i
  simp only [R, addRingMeanEquiv_symm_fst, quadraticRingCenteredIncrement]
  rw [hZ, zero_div, sub_zero, hB]
  simp_rw [hA, ← Finset.mul_sum]
  ring

theorem exists_quadraticRingGaussianIncrementLaw_centered_innovation {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    ∃ K > (0 : ℝ), ∀ k : ℕ, ∃ A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ,
      (∀ x, (∑ i, |(A *ᵥ x) i|) ≤ K * ∑ i, |x i|) ∧
      (∀ x, (∑ i, |(Aᵀ *ᵥ x) i|) ≤ K * ∑ i, |x i|) ∧
      (∀ x, (∑ i, (A *ᵥ x) i) = 0) ∧
      ∀ {W : ℝ}, 0 < W →
        (quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements (k + 1))) =
          ((stdGaussian (EuclideanSpace ℝ (Fin (k + 1)))).map (rectangularEuclideanLinear A)).map
            (scaledCenteredRingIncrement k W) := by
  obtain ⟨K, hK, h⟩ := exists_quadraticRingGaussianIncrementLaw_centered_innovation_of_bulk
    (sub_pos.mpr hq') (sub_le_self 1 hq)
  exact ⟨K, hK, h hq (by ring_nf; exact le_rfl)⟩

end NHBandPoisson
