module

public import NHBandPoisson.CrossoverPhysicalSpatialScaleInvariance

/-! The full Volterra residual is uniformly Hilbert–Schmidt bounded
when the number of spatial blocks is of order the width. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l + 1)
local notation "F" => Fin (k + 1)
local notation "P" => F × F
local notation "M" => Matrix F F ℂ
local notation "T" => Matrix P P ℂ

private theorem norm_crossoverPinnedSourceEntry_regular_le
    (G : J → M) (D B : M) (a : J → ℂ) (i e : J) (p q : P) {U : ℝ} (hU : 0 ≤ U)
    (hD : ‖D - a i • (1 : M)‖ ≤ U) (hB : ‖B - a i • (1 : M)‖ ≤ U)
    (hG : ∀ j, ‖G j‖ ≤ U) (hS : ‖(∑ j, ginibreRingOrdinaryWeight i j • G j : M)⁻¹‖ ≤ U) :
    ‖crossoverPinnedSourceEntry ginibreRingOrdinaryWeight G D B a i e p q‖ ≤ U + U ^ 3 := by
  let S := (∑ j, ginibreRingOrdinaryWeight i j • G j : M)
  let D₀ := D - a i • (1 : M)
  let B₀ := B - a i • (1 : M)
  let A (j : J) : T := if e < j then (B₀ * S⁻¹ * G j) ⊗ₖ (1 : M) else 0
  have hFirst : ‖(if e < i then (1 : M) ⊗ₖ D₀ else (0 : T)) p q‖ ≤ U := by
    split_ifs with h
    · rw [Matrix.kronecker_apply, norm_mul]
      have h₁ : ‖(1 : M) p.1 q.1‖ ≤ 1 := (norm_entry_le_ginibreL2OperatorNorm _ _ _).trans_eq norm_one
      exact (mul_le_mul h₁ ((norm_entry_le_ginibreL2OperatorNorm _ _ _).trans hD) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    · simpa only [Matrix.zero_apply, norm_zero] using hU
  have hA (j : J) : ‖A j p q‖ ≤ U ^ 3 := by
    unfold A
    split_ifs
    · calc
        _ ≤ ‖(B₀ * S⁻¹ * G j) ⊗ₖ (1 : M)‖ := norm_entry_le_ginibreL2OperatorNorm _ _ _
        _ ≤ ‖B₀ * S⁻¹ * G j‖ := l2_norm_ginibreKronecker_one_le _
        _ ≤ (U * U) * U := (norm_mul_le _ _).trans (mul_le_mul
          ((norm_mul_le _ _).trans (mul_le_mul hB hS (norm_nonneg _) hU)) (hG j) (norm_nonneg _) (by positivity))
        _ = _ := by ring
    · simp only [Matrix.zero_apply, norm_zero]; positivity
  have hSum : ‖∑ j, ginibreRingOrdinaryWeight i j * A j p q‖ ≤ U ^ 3 := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j, ‖ginibreRingOrdinaryWeight i j‖ * U ^ 3 := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hA j) (norm_nonneg _)
      _ ≤ 1 * U ^ 3 := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_norm_ginibreRingOrdinaryWeight_le i) (by positivity)
      _ = _ := one_mul _
  unfold crossoverPinnedSourceEntry
  simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact (norm_sub_le _ _).trans (add_le_add hFirst hSum)

theorem norm_crossoverArcLiftedSourceResidual_entry_le
    (G : J → M) (D B : M) (a : J → ℂ) (L R : J → T) {ε U : ℝ} (hε : 0 ≤ ε) (hU : 0 ≤ U)
    (hD : ∀ i, ‖D - a i • (1 : M)‖ ≤ U) (hB : ∀ i, ‖B - a i • (1 : M)‖ ≤ U)
    (hG : ∀ j, ‖G j‖ ≤ U) (hS : ∀ i, ‖(∑ j, ginibreRingOrdinaryWeight i j • G j : M)⁻¹‖ ≤ U)
    (hL : ∀ i, ‖L i‖ ≤ U) (hR : ∀ i, ‖R i‖ ≤ U) (i e : J) (p q : P) :
    ‖crossoverArcLiftedSourceResidual G D B a L R ε (i, p) (e, q)‖ ≤
      ε * ((k + 1 : ℝ) ^ 4 * U ^ 2 * (U + U ^ 3)) := by
  let C := (k + 1 : ℝ) ^ 4 * U ^ 2 * (U + U ^ 3)
  let M₀ := crossoverPinnedSourceEntry ginibreRingOrdinaryWeight G D B a i e
  have hM (v w : P) : ‖M₀ v w‖ ≤ U + U ^ 3 :=
    norm_crossoverPinnedSourceEntry_regular_le G D B a i e v w hU (hD i) (hB i) hG (hS i)
  have hProduct (w : P) : ‖(L i * M₀) p w‖ ≤ (k + 1 : ℝ) ^ 2 * (U * (U + U ^ 3)) := by
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _v : P, U * (U + U ^ 3) := Finset.sum_le_sum fun v _ => by
        rw [norm_mul]
        exact mul_le_mul ((norm_entry_le_ginibreL2OperatorNorm _ _ _).trans (hL i)) (hM v w)
          (norm_nonneg _) hU
      _ = _ := by simp [Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, pow_two]
  change ‖(ε : ℂ) * (L i * M₀ * R e) p q‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε]
  apply mul_le_mul_of_nonneg_left _ hε
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _w : P, ((k + 1 : ℝ) ^ 2 * (U * (U + U ^ 3))) * U := Finset.sum_le_sum fun w _ => by
      rw [norm_mul]
      exact mul_le_mul (hProduct w) ((norm_entry_le_ginibreL2OperatorNorm _ _ _).trans (hR e))
        (norm_nonneg _) (by positivity)
    _ = _ := by
      simp only [C, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Nat.cast_mul, Nat.cast_succ, nsmul_eq_mul]
      ring

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4000 in
theorem ginibreComplexFrobeniusSq_crossoverArcLiftedSourceResidual_le
    (G : J → M) (D B : M) (a : J → ℂ) (L R : J → T) {W U : ℝ} (hW : 0 < W) (hU : 0 ≤ U)
    (hD : ∀ i, ‖D - a i • (1 : M)‖ ≤ U) (hB : ∀ i, ‖B - a i • (1 : M)‖ ≤ U)
    (hG : ∀ j, ‖G j‖ ≤ U) (hS : ∀ i, ‖(∑ j, ginibreRingOrdinaryWeight i j • G j : M)⁻¹‖ ≤ U)
    (hL : ∀ i, ‖L i‖ ≤ U) (hR : ∀ i, ‖R i‖ ≤ U) :
    let ε := (Real.sqrt ((l + 1 : ℝ) * W))⁻¹
    ginibreComplexFrobeniusSq (crossoverArcLiftedSourceResidual G D B a L R ε) ≤
      (l + 1 : ℝ) / W * ((k + 1 : ℝ) ^ 6 * U ^ 2 * (U + U ^ 3)) ^ 2 := by
  intro ε
  let C := (k + 1 : ℝ) ^ 4 * U ^ 2 * (U + U ^ 3)
  have hε : 0 ≤ ε := by positivity
  have hEntry (i e : J) (p q : P) :
      ‖crossoverArcLiftedSourceResidual G D B a L R ε (i, p) (e, q)‖ ≤ ε * C :=
    norm_crossoverArcLiftedSourceResidual_entry_le G D B a L R hε hU hD hB hG hS hL hR i e p q
  have hScale : ε ^ 2 * ((l + 1 : ℝ) * W) = 1 := by
    simp only [ε, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ (l + 1 : ℝ) * W)]
    exact inv_mul_cancel₀ (by positivity)
  have hFactor : ε ^ 2 * (l + 1 : ℝ) = 1 / W :=
    (eq_div_iff hW.ne').mpr (by rw [mul_assoc, hScale])
  unfold ginibreComplexFrobeniusSq
  calc
    _ ≤ ∑ _q : J × P, ∑ _p : J × P, (ε * C) ^ 2 := Finset.sum_le_sum fun q _ =>
      Finset.sum_le_sum fun p _ => pow_le_pow_left₀ (norm_nonneg _) (hEntry p.1 q.1 p.2 q.2) 2
    _ = (l + 1 : ℝ) * (ε ^ 2 * (l + 1 : ℝ)) * ((k + 1 : ℝ) ^ 2 * C) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Nat.cast_mul, Nat.cast_succ, nsmul_eq_mul]
      ring
    _ = _ := by rw [hFactor]; unfold C; ring

theorem ginibreComplexFrobeniusSq_ginibreRingSpatialLiftedResidual_le_of_heightFrame
    (x : GinibreHermitianComponent (k + 1) → RingIncrements (l + 1)) (B D : M) (a : J → ℂ)
    {W U : ℝ} (hW : 0 < W) (hU : 0 ≤ U)
    (hD : ∀ i, ‖D - a i • (1 : M)‖ ≤ U) (hB : ∀ i, ‖B - a i • (1 : M)‖ ≤ U) :
    let Q₀ := ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    let Q := ginibreRingFrameNormalScale l • Q₀
    let F₀ (i : J) := (ginibreRingBlockRows Q₀ i)ᴴ * ginibreRingBlockRows Q₀ i
    let L (i : J) := ginibreRingBlockRows Q₀ i ⊗ₖ (1 : M)
    (∀ i, ‖F₀ i‖ ≤ U) →
    (∀ i, IsUnit (∑ j, ginibreRingOrdinaryWeight i j • F₀ j : M).det) →
    (∀ i, ‖(∑ j, ginibreRingOrdinaryWeight i j • F₀ j : M)⁻¹‖ ≤ U) →
    (∀ i, ‖L i‖ ≤ U) → (∀ i, ‖(L i)⁻¹‖ ≤ U) →
    let ε := (Real.sqrt ((l + 1 : ℝ) * W))⁻¹
    ginibreComplexFrobeniusSq (ginibreRingSpatialResidualBySite Q B D a ε * ginibreRingCutAmplitudeTransfer Q) ≤
      (l + 1 : ℝ) / W * ((k + 1 : ℝ) ^ 6 * U ^ 2 * (U + U ^ 3)) ^ 2 := by
  intro Q₀ Q F₀ L hF hS hSi hL hLi ε
  have hLUnit (i : J) : IsUnit (L i).det := by
    have hi := ((ginibreFramePhysicalPrefix_isUnit_det x) i).star
    rw [← Matrix.det_conjTranspose] at hi
    exact (ginibreKronecker_one_det_inv (ginibreFramePhysicalPrefix x i)ᴴ hi).1
  change ginibreComplexFrobeniusSq (ginibreRingSpatialResidualBySite
    (ginibreRingFrameNormalScale l • Q₀) B D a ε *
      ginibreRingCutAmplitudeTransfer (ginibreRingFrameNormalScale l • Q₀)) ≤ _
  rw [ginibreRingSpatialResidualBySite_mul_cutAmplitudeTransfer_smul_frame Q₀ B D a ε
      (ginibreRingFrameNormalScale_ne_zero l) hS hLUnit,
    ginibreRingSpatialResidualBySite_mul_cutAmplitudeTransfer_eq_liftedSource]
  exact ginibreComplexFrobeniusSq_crossoverArcLiftedSourceResidual_le F₀ D B a L (fun i => (L i)⁻¹)
    hW hU hD hB hF hSi hL hLi

end NHBandPoisson
