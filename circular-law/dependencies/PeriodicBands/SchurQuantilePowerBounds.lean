module

public import PeriodicBands.SchurInverseSingularBounds

/-! # A power quantile bound is preserved by a Schur-prefix step

This is the deterministic induction behind the last paragraph of C.10.
The lower index is multiplied by 13, and the power and constant are
explicit. Probabilistic pivot hypotheses are discharged separately.
-/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

def MatrixQuantileBound {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M q₀ : ℕ) (K H : ℝ) (d : ℕ) (A : Matrix ι κ ℂ) : Prop :=
  ∀ q : ℕ, q₀ ≤ q → q ≤ M → matrixSingularValues A q ≤ K * H ^ d * ((M : ℝ) / q) ^ d

theorem quantile_thirteenth_floor {j : ℕ} (hj : 26 ≤ j) :
    0 < j / 13 ∧ 13 * (j / 13) ≤ j ∧ j ≤ 26 * (j / 13) := by omega

theorem schur_inverse_quantile_power_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ)
    (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ)
    (hA : IsUnit A) (hP : IsUnit (D - C * A⁻¹ * B))
    {M q₀ d : ℕ} {K H : ℝ} (hK : 1 ≤ K) (hH : 1 ≤ H)
    (hAI : MatrixQuantileBound M q₀ K H d A⁻¹)
    (hB : MatrixQuantileBound M q₀ K H d B)
    (hC : MatrixQuantileBound M q₀ K H d C)
    (hPI : MatrixQuantileBound M q₀ K H d (D - C * A⁻¹ * B)⁻¹) :
    MatrixQuantileBound M (max 26 (13 * q₀))
      (5 * K ^ 5 * (26 : ℝ) ^ (5 * d)) H (5 * d) (Matrix.fromBlocks A B C D)⁻¹ := by
  intro j hj hjM
  have hj26 : 26 ≤ j := (le_max_left _ _).trans hj
  have hjq₀ : 13 * q₀ ≤ j := (le_max_right _ _).trans hj
  let q := j / 13
  obtain ⟨hq, hqj, hjq⟩ := quantile_thirteenth_floor hj26
  have hq₀ : q₀ ≤ q := by dsimp only [q]; omega
  have hqM : q ≤ M := by dsimp only [q]; omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hjR : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hjqR : (j : ℝ) ≤ 26 * q := by exact_mod_cast hjq
  have hRatio : (M : ℝ) / q ≤ 26 * ((M : ℝ) / j) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hqR hjR).mpr
    have h := mul_le_mul_of_nonneg_left hjqR hM0
    nlinarith
  have hRatioOne : (1 : ℝ) ≤ (M : ℝ) / q :=
    (le_div_iff₀ hqR).mpr (by simpa using (show (q : ℝ) ≤ M by exact_mod_cast hqM))
  have hR : 1 ≤ K * H ^ d * ((M : ℝ) / q) ^ d := by
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hH)) (one_le_pow₀ hRatioOne)
  have hBound := schur_inverse_singular_uniform_bound A B C D hA hP q hR
    (hAI q hq₀ hqM) (hB q hq₀ hqM) (hC q hq₀ hqM) (hPI q hq₀ hqM)
  have hMono := (Matrix.fromBlocks A B C D)⁻¹.toEuclideanLin.singularValues_antitone hqj
  change matrixSingularValues (Matrix.fromBlocks A B C D)⁻¹ j ≤
    matrixSingularValues (Matrix.fromBlocks A B C D)⁻¹ (13 * q) at hMono
  apply (hMono.trans hBound).trans
  calc
    5 * (K * H ^ d * ((M : ℝ) / q) ^ d) ^ 5 ≤
        5 * (K * H ^ d * (26 * ((M : ℝ) / j)) ^ d) ^ 5 := by
      gcongr
    _ = _ := by
      simp only [mul_pow, ← pow_mul]
      ring

end PeriodicBands
