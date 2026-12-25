module

public import NHBandPoisson.CrossoverFilteredOrientedSum

/-! At fixed rank the cyclic linear and centered quadratic readouts
have a common second-moment bound uniformly in bulk parameters. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent (k + 1)
local notation "A[" k "]" => Fin 2 × K[k]
local notation "U[" k "," L "]" => Fin L × K[k] → ℝ
local notation "μ[" k "," L "]" => Measure.pi (fun _ : Fin L × K[k] ↦ gaussianReal 0 1)

set_option maxHeartbeats 6000000 in
theorem exists_crossoverFilteredOrientedSum_second_moment_bound (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {q : ℝ}, 0 ≤ q → q ≤ 1 - δ → ∀ {n : ℕ}, 1 ≤ n →
      let L := n + 1
      let T := Finset.range L
      let w := crossoverScalarARWeight q L
      let y := crossoverFilteredFrameField (k := k) T w
      let v := crossoverAdjacentCovarianceMatrix (crossoverScalarFilterVariance L w) (crossoverScalarFilterAdjacentCovariance L w)
      (∀ a : A[k], let F (x : U[k,L]) := ∑ i, crossoverCubicLocalComponent (y x) i a
        Integrable (fun x ↦ ‖F x‖^2) μ[k,L] ∧
        (∫ x, ‖F x‖^2 ∂μ[k,L]) ≤ (L : ℝ) * C) ∧
      (∀ a b : A[k], let F (x : U[k,L]) := ∑ i, (crossoverCubicLocalComponent (y x) i a *
        crossoverCubicLocalComponent (y x) i b - crossoverFrameComplexPairCovariance v a b)
        Integrable (fun x ↦ ‖F x‖^2) μ[k,L] ∧
        (∫ x, ‖F x‖^2 ∂μ[k,L]) ≤ (L : ℝ) * C) := by
  let c₁ (a : A[k]) := crossoverOrientedComponentRealWeight a.2
  let c₂ (a b : A[k]) (p : Fin 2 × Fin 2) := c₁ a p.1 * c₁ b p.2
  let D := 12 / δ^2
  let B₁ (a : A[k]) := 2 * (∑ j, ‖c₁ a j‖^2) * crossoverCyclicMonomialVarianceBound 1 * D^2
  let B₂ (ab : A[k] × A[k]) := 4 * (∑ p, ‖c₂ ab.1 ab.2 p‖^2) * crossoverCyclicMonomialVarianceBound 2 * D^4
  have hB₁ (a : A[k]) : 0 ≤ B₁ a := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (crossoverCyclicMonomialVarianceBound_nonneg _)) (sq_nonneg _)
  have hB₂ (ab : A[k] × A[k]) : 0 ≤ B₂ ab := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (crossoverCyclicMonomialVarianceBound_nonneg _)) (by positivity)
  let C := (∑ a, B₁ a) + (∑ ab, B₂ ab)
  have hC₁ : ∀ a, B₁ a ≤ C := fun a ↦
    (Finset.single_le_sum (fun a _ ↦ hB₁ a) (Finset.mem_univ a)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun a _ ↦ hB₂ a))
  have hC₂ : ∀ ab, B₂ ab ≤ C := fun ab ↦
    (Finset.single_le_sum (fun ab _ ↦ hB₂ ab) (Finset.mem_univ ab)).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun a _ ↦ hB₁ a))
  refine ⟨C, add_nonneg (Finset.sum_nonneg fun a _ ↦ hB₁ a) (Finset.sum_nonneg fun ab _ ↦ hB₂ ab), ?_⟩
  intro q hq hBulk n hn L T w y v
  let e := (finRotate L).symm
  have hW : (∑ j ∈ T, |w j|) ≤ D := by
    simpa only [Nat.Ico_zero_eq_range, pow_zero, mul_one] using
      (sum_abs_crossoverScalarARWeight_tail_le hq hδ hδ' hBulk (Nat.succ_pos n) (Nat.zero_le L))
  constructor
  · intro a F
    have h := integrable_and_integral_norm_sq_crossoverComplexCenteredFilteredSum e T w
      (fun _ : Fin 2 ↦ ![a.1.val]) (fun j ↦ ![crossoverOrientedComponentRealLabel a.2 j]) (c₁ a)
    have hF : ∀ x, F x = ∑ j : Fin 2, c₁ a j *
        ((∑ i, crossoverCenteredFilteredCoordinateMonomial e T w ![a.1.val]
          ![crossoverOrientedComponentRealLabel a.2 j] i x : ℝ) : ℂ) :=
      fun x ↦ sum_crossoverFilteredCubicLocalComponent_eq_centered T w a x
    refine ⟨by simpa only [hF] using h.1, ?_⟩
    simp only [hF]
    refine h.2.trans ?_
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    calc
      _ ≤ 2 * (∑ j : Fin 2, ‖c₁ a j‖^2) *
          ((L : ℝ) * crossoverCyclicMonomialVarianceBound 1 * D^2) := by
        gcongr
        exact mul_nonneg (Nat.cast_nonneg _) (crossoverCyclicMonomialVarianceBound_nonneg 1)
      _ = (L : ℝ) * B₁ a := by unfold B₁; ring
      _ ≤ (L : ℝ) * C := mul_le_mul_of_nonneg_left (hC₁ a) (Nat.cast_nonneg _)
  · intro a b F
    let M (p : Fin 2 × Fin 2) := ![crossoverOrientedComponentRealLabel a.2 p.1, crossoverOrientedComponentRealLabel b.2 p.2]
    have h := integrable_and_integral_norm_sq_crossoverComplexCenteredFilteredSum e T w
      (fun _ : Fin 2 × Fin 2 ↦ ![a.1.val, b.1.val]) M (c₂ a b)
    have hF : ∀ x, F x = ∑ p, c₂ a b p *
        ((∑ i, crossoverCenteredFilteredCoordinateMonomial e T w ![a.1.val, b.1.val] (M p) i x : ℝ) : ℂ) :=
      fun x ↦ sum_crossoverFilteredCubicLocalPair_eq_centered hq hδ hδ' hBulk hn a b x
    refine ⟨by simpa only [hF] using h.1, ?_⟩
    simp only [hF]
    refine h.2.trans ?_
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_ofNat, Nat.reduceMul]
    calc
      _ ≤ 4 * (∑ p : Fin 2 × Fin 2, ‖c₂ a b p‖^2) *
          ((L : ℝ) * crossoverCyclicMonomialVarianceBound 2 * D^4) := by
        gcongr
        exact mul_nonneg (Nat.cast_nonneg _) (crossoverCyclicMonomialVarianceBound_nonneg 2)
      _ = (L : ℝ) * B₂ (a,b) := by unfold B₂; ring
      _ ≤ (L : ℝ) * C := mul_le_mul_of_nonneg_left (hC₂ (a,b)) (Nat.cast_nonneg _)

end NHBandPoisson
