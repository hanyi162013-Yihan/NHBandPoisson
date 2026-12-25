module

public import NHBandPoisson.CrossoverSourceCompactChartClosure
public import NHBandPoisson.CrossoverSourceCompactOrbitalAverage

/-! The physical three-point angular inverse can be removed from the
quadratic orbital average uniformly on a sufficiently small decoded tube. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "G" => ComplexUnitary (Fin k)

open scoped Matrix.Norms.Operator in
private theorem continuous_crossoverSourceCompact_exp :
    Continuous (ginibreMatrixExponential (k := k)) := NormedSpace.exp_continuous

set_option maxHeartbeats 5000000 in
theorem exists_norm_crossoverSourceCompact_angularInverse_orbital_sub_le_anchored
    (D : M) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (u₀ : G) (l : ℕ), 3 ≤ l+1 → ∀ (ξ : Fin (l+1) → M),
      ∀ hHerm : ∀ i, (ξ i).IsHermitian,
      (∀ i, ‖ξ i‖ ≤ δ) →
      let γ i := ginibreHermitianExponential (ξ i) (hHerm i)
      ginibreOrderedFinProduct γ = 1 →
      let U (i : Fin (l+1)) := u₀ * ginibreGroupIntervalProduct γ 0 i.val
      let Γ i := ginibreRingRadialAngularFactor U i
      (∀ i, IsUnit (Γ i).det) ∧
      ‖(∑ i, (ginibreConjugatedSource D (U i) * (Γ i)⁻¹ * Dᴴ).trace) / (l+1 : ℂ) -
        (∑ i, (ginibreConjugatedSource D (U i) * Dᴴ).trace) / (l+1 : ℂ)‖ ≤ ε := by
  let C := (k : ℝ)^5 * ‖D‖ * ‖Dᴴ‖ + 1
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨r, hr, hInv⟩ := exists_ginibreInverse_near_one (k := k) (div_pos hε hC)
  let e := r / (((k : ℝ)^2) + 1)
  have he : 0 < e := by unfold e; positivity
  let E (A : M) := ginibreMatrixExponential (Complex.I • A)
  have hE : Continuous E :=
    continuous_crossoverSourceCompact_exp.comp
      (continuous_const_smul Complex.I)
  have hE₀ : E 0 = 1 := by simp [E, ginibreMatrixExponential]
  have hNear : ∀ᶠ A in 𝓝 (0 : M), ‖E A - 1‖ < e := by
    have h : Tendsto E (𝓝 (0 : M)) (𝓝 (E 0)) := hE.continuousAt
    rw [hE₀] at h
    simpa only [Metric.mem_ball, dist_eq_norm] using h.eventually (Metric.ball_mem_nhds _ he)
  obtain ⟨s, hs, hExp⟩ := Metric.eventually_nhds_iff_ball.mp hNear
  refine ⟨s/2, half_pos hs, ?_⟩
  intro u₀ l hl ξ hHerm hSize γ hClosed U Γ
  have hU (i : Fin (l + 1)) : ‖(U i).val‖ ≤ 1 :=
    (Matrix.norm_le_iff zero_le_one).mpr (norm_complexUnitary_entry_le_one (U i))
  have hStep (i : Fin (l+1)) : ‖(U (finRotate (l+1) i)).val - (U i).val‖ ≤ (k : ℝ) * e := by
    have hMem : ξ i ∈ Metric.ball (0 : M) s := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (hSize i).trans_lt (half_lt_self hs)
    have h := crossoverSourceCompact_cyclicPrefix_step γ hClosed i
    change ginibreGroupIntervalProduct γ 0 (finRotate (l+1) i).val =
      ginibreGroupIntervalProduct γ 0 i.val * γ i at h
    have hStep' : U (finRotate (l+1) i) = U i * γ i := by
      unfold U
      rw [h,mul_assoc]
    rw [hStep']
    change ‖(U i).val * E (ξ i) - (U i).val‖ ≤ _
    rw [show (U i).val * E (ξ i) - (U i).val = (U i).val * (E (ξ i)-1) by
      simp only [Matrix.mul_sub, Matrix.mul_one]]
    refine (norm_mul_matrix_entrywise_le _ _).trans ?_
    have hNorm : ‖(U i).val‖ * ‖E (ξ i) - 1‖ ≤ e :=
      (mul_le_mul (hU i) (hExp _ hMem).le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hNorm (Nat.cast_nonneg k)
  have hΓ (i : Fin (l+1)) : IsUnit (Γ i).det ∧ ‖(Γ i)⁻¹ - (1 : M)‖ < ε/C := by
    apply hInv
    refine (norm_ginibreRingRadialAngularFactor_sub_one_le hl U (by positivity) hStep i).trans ?_
    have h := mul_le_mul_of_nonneg_right (show 2 * (k : ℝ) / 3 * k ≤ (k : ℝ)^2 + 1 by
      nlinarith only [sq_nonneg (k : ℝ)]) he.le
    unfold e at h ⊢
    rw [← mul_assoc]
    exact h.trans_eq (by field_simp)
  refine ⟨fun i ↦ (hΓ i).1, ?_⟩
  have hTrace (i : Fin (l+1)) :
      ‖(ginibreConjugatedSource D (U i) * (Γ i)⁻¹ * Dᴴ).trace -
        (ginibreConjugatedSource D (U i) * Dᴴ).trace‖ ≤ ε := by
    let B := ginibreConjugatedSource D (U i)
    let A := (Γ i)⁻¹ - (1 : M)
    have hB : ‖B‖ ≤ (k : ℝ)^2 * ‖D‖ := by
      unfold B ginibreConjugatedSource
      have hU' : ‖(U i).valᴴ‖ ≤ 1 := by simpa only [Matrix.norm_conjTranspose] using hU i
      have hFirst : ‖(U i).valᴴ * D‖ ≤ (k : ℝ) * ‖D‖ := by
        refine (norm_mul_matrix_entrywise_le _ _).trans ?_
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hU' (Nat.cast_nonneg k)) (norm_nonneg _)).trans_eq (by ring)
      calc
        _ ≤ (k : ℝ) * ‖(U i).valᴴ * D‖ * ‖(U i).val‖ := norm_mul_matrix_entrywise_le _ _
        _ ≤ (k : ℝ) * ((k : ℝ) * ‖D‖) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hFirst (Nat.cast_nonneg _)) (hU i)
            (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hEq :
        (B * (Γ i)⁻¹ * Dᴴ).trace - (B * Dᴴ).trace = (B * A * Dᴴ).trace := by
      simp only [A, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.trace_sub]
    rw [hEq]
    refine (norm_trace_le_card_mul_entrywise_norm _).trans ?_
    have hA : ‖A‖ ≤ ε/C := (hΓ i).2.le
    have hFirst : ‖B * A‖ ≤ (k : ℝ) * ((k : ℝ)^2 * ‖D‖) * (ε/C) :=
      (norm_mul_matrix_entrywise_le _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _))
        hA (norm_nonneg _) (by positivity))
    refine (mul_le_mul_of_nonneg_left ((norm_mul_matrix_entrywise_le _ _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFirst (Nat.cast_nonneg _)) (norm_nonneg _)))
      (Nat.cast_nonneg _)).trans ?_
    have hEq' : ((k : ℝ) * ((k : ℝ) * (((k : ℝ) * ((k : ℝ)^2 * ‖D‖)) * (ε / C)) * ‖Dᴴ‖)) =
        ((k : ℝ)^5 * ‖D‖ * ‖Dᴴ‖) * (ε / C) := by ring
    rw [hEq']
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (div_nonneg hε.le hC.le)).trans_eq
      (by change C * (ε / C) = ε; field_simp)
  rw [← sub_div, norm_div, ← Finset.sum_sub_distrib,
    show (l + 1 : ℂ) = ((l + 1 : ℕ) : ℂ) by simp, Complex.norm_natCast]
  refine (div_le_iff₀ (by positivity)).mpr ?_
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hTrace i).trans_eq ?_)
  simp [nsmul_eq_mul, Nat.cast_add, mul_comm]

set_option maxHeartbeats 5000000 in
theorem exists_norm_crossoverSourceCompact_angularInverse_orbital_sub_le
    (D : M) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (l : ℕ), 3 ≤ l+1 → ∀ (ξ : Fin (l+1) → M),
      ∀ hHerm : ∀ i, (ξ i).IsHermitian,
      (∀ i, ‖ξ i‖ ≤ δ) →
      let γ i := ginibreHermitianExponential (ξ i) (hHerm i)
      ginibreOrderedFinProduct γ = 1 →
      let U (i : Fin (l+1)) := ginibreGroupIntervalProduct γ 0 i.val
      let Γ i := ginibreRingRadialAngularFactor U i
      (∀ i, IsUnit (Γ i).det) ∧
      ‖(∑ i, (ginibreConjugatedSource D (U i) * (Γ i)⁻¹ * Dᴴ).trace) / (l+1 : ℂ) -
        (∑ i, (ginibreConjugatedSource D (U i) * Dᴴ).trace) / (l+1 : ℂ)‖ ≤ ε := by
  obtain ⟨δ,hδ,h⟩ := exists_norm_crossoverSourceCompact_angularInverse_orbital_sub_le_anchored D hε
  exact ⟨δ,hδ,by simpa only [one_mul] using h (1:G)⟩

end NHBandPoisson
