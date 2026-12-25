module

public import PeriodicBands.ComplexEntryOrthogonalRowBound
public import PeriodicBands.ComplexEntryFiniteFamilySmallBall

/-! # Both small-ball inputs allow complex weights bounded above and away from zero -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw.Section4 ContinuousLinearMap
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

theorem finite_family_centered_complex_scalar_weights
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → CenteredUnitLaw) {ell : ℝ} (hell : 0 < ell) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, ∀ tags : Fin n → F,
      ∀ a θ : Fin n → ℂ, ∀ s : Finset (Fin n), s.Nonempty → ∀ β : ℝ, ∀ u : ℂ,
      0 < β → (∀ i ∈ s, β ≤ ‖a i‖) → (∀ i ∈ s, ell ≤ ‖θ i‖) →
      (Measure.pi (fun i : Fin n => (laws (tags i)).law)).real
        {x | ‖complexEntryLinearForm (fun i => a i * θ i) x - u‖ < c * β} ≤ C / Real.sqrt s.card := by
  obtain ⟨c, C, hc, hC, hSmall⟩ := finite_family_centered_complex_entry_small_ball laws
  refine ⟨c * ell, C, mul_pos hc hell, hC, ?_⟩
  intro n tags a θ s hs β u hβ ha hθ
  have hCoeff (i : Fin n) (hi : i ∈ s) : β * ell ≤ ‖a i * θ i‖ := by
    rw [norm_mul]
    exact mul_le_mul (ha i hi) (hθ i hi) hell.le (norm_nonneg _)
  have h := hSmall n tags (fun i => a i * θ i) s hs (β * ell) u (mul_pos hβ hell) hCoeff
  have hRadius : (c * ell) * β = c * (β * ell) := by ring
  rw [hRadius]
  exact h

theorem complex_diagonal_coisometry_norm_bound {r w : ℕ} (P : Matrix (Fin r) (Fin w) ℂ)
    (hP : P * P.conjTranspose = 1) (θ : Fin w → ℂ) {L : ℝ} (hL : 0 ≤ L)
    (hθ : ∀ j, ‖θ j‖ ≤ L) : ‖P * Matrix.diagonal θ‖ ≤ L := by
  have hDiag : ‖Matrix.diagonal θ‖ ≤ L := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hL).mpr hθ
  exact (Matrix.l2_opNorm_mul _ _).trans
    (by simpa only [one_mul] using mul_le_mul (coisometry_norm_le_one P hP) hDiag (norm_nonneg _) zero_le_one)

theorem complex_diagonal_coisometry_energy_lower {r w : ℕ} (P : Matrix (Fin r) (Fin w) ℂ)
    (hP : P * P.conjTranspose = 1) (θ : Fin w → ℂ) {ell : ℝ} (hell : 0 ≤ ell)
    (hθ : ∀ j, ell ≤ ‖θ j‖) : ell ^ 2 * r ≤ ∑ i, ∑ j, ‖(P * Matrix.diagonal θ) i j‖ ^ 2 := by
  rw [← coisometry_total_energy P hP, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [Matrix.mul_diagonal, norm_mul, mul_pow]
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hell (hθ j) 2) (sq_nonneg ‖P i j‖)
  simpa only [mul_comm] using h

theorem complex_diagonal_affine_image {r w : ℕ} (P : Matrix (Fin r) (Fin w) ℂ)
    (θ b x : Fin w → ℂ) :
    complexEntryAffineVector (P * Matrix.diagonal θ) (P *ᵥ b) x =
      WithLp.toLp 2 (P *ᵥ (fun j => θ j * x j + b j)) := by
  ext i
  simp only [complexEntryAffineVector, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Matrix.mul_diagonal]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem finite_family_centered_complex_weighted_row_projection
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → CenteredUnitLaw)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) :
    ∃ a : ℝ, 0 < a ∧ ∀ w : ℕ, ∀ tags : Fin w → F, ∀ θ : Fin w → ℂ,
      (∀ j, ‖θ j‖ ∈ Set.Icc ell L) → ∀ b : Fin w → ℂ,
      ∀ R : EuclideanSpace ℂ (Fin w) →L[ℂ] EuclideanSpace ℂ (Fin w), IsStarProjection R →
      ∀ r : ℕ, r ≤ Module.finrank ℂ R.range →
      (Measure.pi (fun j => (laws (tags j)).law)).real
        {x | ‖R (WithLp.toLp 2 (fun j => θ j * x j + b j))‖ < a * Real.sqrt (r : ℝ)} ≤
        3 * Real.exp (-a * r) := by
  obtain ⟨a, ha, hSmall⟩ := finite_family_centered_complex_projection_small_ball laws hL (sq_pos_of_pos hell)
  refine ⟨a, ha, ?_⟩
  intro w tags θ hθ b R hR r hr
  obtain ⟨P, hP, hNorm⟩ := starProjection_coisometry_representation R hR
  have hT := complex_diagonal_coisometry_norm_bound P hP θ hL.le (fun j => (hθ j).2)
  have hMass : ell ^ 2 * (r : ℝ) ≤ ∑ i, ∑ j, ‖(P * Matrix.diagonal θ) i j‖ ^ 2 := by
    have hRank : (r : ℝ) ≤ (Module.finrank ℂ R.range : ℝ) := by exact_mod_cast hr
    exact (mul_le_mul_of_nonneg_left hRank (sq_nonneg ell)).trans
      (complex_diagonal_coisometry_energy_lower P hP θ hell.le (fun j => (hθ j).1))
  have h := hSmall _ _ tags (P * Matrix.diagonal θ) hT (P *ᵥ b) r (Nat.cast_nonneg _) hMass
  have hImageNorm (x : Fin w → ℂ) : ‖complexEntryAffineVector (P * Matrix.diagonal θ) (P *ᵥ b) x‖ =
      ‖R (WithLp.toLp 2 (fun j => θ j * x j + b j))‖ := by
    rw [complex_diagonal_affine_image]
    exact hNorm (WithLp.toLp 2 (fun j => θ j * x j + b j))
  simpa only [hImageNorm] using h

end PeriodicBands
