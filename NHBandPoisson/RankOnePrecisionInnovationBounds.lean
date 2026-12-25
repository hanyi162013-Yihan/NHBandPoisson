module

public import NHBandPoisson.RankOnePrecisionInnovation
public import NHBandPoisson.InverseRankOneCoerciveBound

/-! The independent-input contraction preserves uniform bounds on
absolute row and column sums in a fixed number of updates. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix

namespace NHBandPoisson

theorem exists_rankOnePrecisionInnovation_sum_abs_bounds {I : Type*} [Fintype I] [DecidableEq I]
    {H A : Matrix I I ℝ} (hH : H.PosDef) (hCov : A * Aᵀ = H⁻¹)
    {K : ℝ} (hK : 0 ≤ K)
    (hA : ∀ x, (∑ i, |(A *ᵥ x) i|) ≤ K * ∑ i, |x i|)
    (hAT : ∀ x, (∑ i, |(Aᵀ *ᵥ x) i|) ≤ K * ∑ i, |x i|)
    {b : ℝ} (hb : 0 ≤ b) (v : I → ℝ) {V : ℝ} (_hV : 0 ≤ V) (hv : (∑ i, |v i|) ≤ V) :
    let H' := H + b • Matrix.vecMulVec v v
    let K' := K * (1 + b * (K * V) ^ 2)
    ∃ A' : Matrix I I ℝ, A' * A'ᵀ = H'⁻¹ ∧
      (∀ x, (∑ i, |(A' *ᵥ x) i|) ≤ K' * ∑ i, |x i|) ∧
      (∀ x, (∑ i, |(A'ᵀ *ᵥ x) i|) ≤ K' * ∑ i, |x i|) := by
  intro H' K'
  let u := Aᵀ *ᵥ v
  let d := u ⬝ᵥ u
  let a := rankOnePrecisionInnovationCoefficient b d
  let B := 1 - a • Matrix.vecMulVec u u
  have hH' : H'.PosDef := hH.add_posSemidef
    ((by simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star v :
      (Matrix.vecMulVec v v).PosSemidef).smul hb)
  have hd : 0 ≤ d := by
    unfold d dotProduct
    exact Finset.sum_nonneg fun i _ ↦ by rw [← pow_two]; positivity
  have ha : 0 ≤ a := rankOnePrecisionInnovationCoefficient_nonneg hb hd
  have ha' : a ≤ b := rankOnePrecisionInnovationCoefficient_le hb hd
  have hU : (∑ i, |u i|) ≤ K * V := (hAT v).trans (mul_le_mul_of_nonneg_left hv hK)
  have hU₀ : 0 ≤ ∑ i, |u i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hBT : Bᵀ = B := by
    unfold B
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, transpose_vecMulVec_self_real]
  have hB (x : I → ℝ) : (∑ i, |(B *ᵥ x) i|) ≤ (1 + b * (K * V) ^ 2) * ∑ i, |x i| := by
    have h := sum_abs_matrix_add_rank_one_mulVec_le (1 : Matrix I I ℝ) u x (-a)
    rw [neg_smul, ← sub_eq_add_neg, Matrix.one_mulVec, abs_neg, abs_of_nonneg ha] at h
    refine h.trans ?_
    have hCoeff : a * (∑ i, |u i|) ^ 2 ≤ b * (K * V) ^ 2 :=
      mul_le_mul ha' (pow_le_pow_left₀ hU₀ hU 2) (sq_nonneg _) hb
    calc
      _ ≤ (∑ i, |x i|) + (b * (K * V) ^ 2) * ∑ i, |x i| :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hCoeff (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      _ = _ := by ring
  refine ⟨A * B, rankOnePrecisionInnovation_covariance hH hCov hb v hH', ?_, ?_⟩
  · intro x
    rw [← Matrix.mulVec_mulVec]
    exact (hA (B *ᵥ x)).trans ((mul_le_mul_of_nonneg_left (hB x) hK).trans_eq (by unfold K'; ring))
  · intro x
    rw [Matrix.transpose_mul, hBT, ← Matrix.mulVec_mulVec]
    have h := (hB (Aᵀ *ᵥ x)).trans (mul_le_mul_of_nonneg_left (hAT x) (by positivity))
    exact h.trans_eq (by unfold K'; ring)

end NHBandPoisson
