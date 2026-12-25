module

public import NHBandPoisson.CrossoverFrameCubicComplexExpansion
public import NHBandPoisson.CrossoverFrameTaylorPhaseInvariant

/-! Averaging fourth-root phase twists removes every unbalanced
monomial of the actual cubic Taylor coefficient. -/

@[expose] public noncomputable section

open scoped ComplexConjugate

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent (k + 1)
local notation "X[" k "]" => HermitianMatrixCoordinates (k + 1)
local notation "I[" k "]" => Fin 2 × K[k]
local notation "R[" k "]" => (Fin 3 → I[k]) × (Fin 3 → Fin 2)

def crossoverFrameCubicBalanced {k : ℕ} (r : Fin 3 → I[k]) : Prop :=
  ∀ i : Fin (k + 1),
    (∑ d, crossoverFrameComplexPositiveCharge (r d).2 i) =
      ∑ d, crossoverFrameComplexNegativeCharge (r d).2 i

instance {k : ℕ} (r : Fin 3 → I[k]) : Decidable (crossoverFrameCubicBalanced r) :=
  inferInstanceAs (Decidable (∀ i : Fin (k + 1),
    (∑ d, crossoverFrameComplexPositiveCharge (r d).2 i) =
      ∑ d, crossoverFrameComplexNegativeCharge (r d).2 i))

def crossoverAdjacentFramePhaseTwist {k : ℕ} (u : Fin (k + 1) → ℂ)
    (p : X[k] × X[k]) : X[k] × X[k] :=
  (crossoverFramePhaseTwist u p.1, crossoverFramePhaseTwist u p.2)

private theorem crossoverAdjacentFrameInput_phaseTwist {k : ℕ}
    (u : Fin (k + 1) → ℂ) (p : X[k] × X[k]) (a : Fin 2) :
    crossoverAdjacentFrameInput (crossoverAdjacentFramePhaseTwist u p) a =
      crossoverFramePhaseTwist u (crossoverAdjacentFrameInput p a) := by
  unfold crossoverAdjacentFrameInput crossoverAdjacentFramePhaseTwist
  split_ifs <;> rfl

set_option maxHeartbeats 5500000 in
theorem sum_crossoverFrameCubicComplexMonomial_phaseTwist {k : ℕ}
    (r : Fin 3 → I[k]) (p : X[k] × X[k]) :
    (∑ a : Fin (k + 1) → Fin 4, crossoverFrameCubicComplexMonomial r
        (crossoverAdjacentFramePhaseTwist (fun i ↦ Complex.I ^ (a i).val) p)) =
      if crossoverFrameCubicBalanced r then (4 : ℂ) ^ (k + 1) * crossoverFrameCubicComplexMonomial r p
      else 0 := by
  let P (i : Fin (k + 1)) := ∑ d, crossoverFrameComplexPositiveCharge (r d).2 i
  let N (i : Fin (k + 1)) := ∑ d, crossoverFrameComplexNegativeCharge (r d).2 i
  let E (i : Fin (k + 1)) := P i + 3 * N i
  let z := crossoverFrameCubicComplexMonomial r p
  have hP (i : Fin (k + 1)) : P i ≤ 3 := by
    calc
      _ ≤ ∑ _ : Fin 3, 1 := Finset.sum_le_sum fun d _ ↦ crossoverFrameComplexPositiveCharge_le_one _ _
      _ = _ := by simp
  have hN (i : Fin (k + 1)) : N i ≤ 3 := by
    calc
      _ ≤ ∑ _ : Fin 3, 1 := Finset.sum_le_sum fun d _ ↦ crossoverFrameComplexNegativeCharge_le_one _ _
      _ = _ := by simp
  have hr (a : Fin (k + 1) → Fin 4) :
      crossoverFrameCubicComplexMonomial r
        (crossoverAdjacentFramePhaseTwist (fun i ↦ Complex.I ^ (a i).val) p) =
      (∏ i, Complex.I ^ (E i * (a i).val)) * z := by
    unfold crossoverFrameCubicComplexMonomial z
    simp_rw [crossoverAdjacentFrameInput_phaseTwist, crossoverFrameComplexComponent_phaseTwist,
      Finset.prod_mul_distrib, crossoverFrameComplexComponentPhase_I_pow]
    congr 1
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro i _
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    unfold E P N
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.mul_sum]
  simp_rw [hr]
  rw [← Finset.sum_mul, ← Fintype.prod_sum (fun i (a : Fin 4) ↦ Complex.I ^ (E i * a.val))]
  have hZero (i : Fin (k + 1)) : E i % 4 = 0 ↔ P i = N i :=
    cubic_phase_exponent_mod_four_eq_zero_iff (hP i) (hN i)
  simp_rw [sum_complex_I_pow_mul, hZero]
  by_cases hB : crossoverFrameCubicBalanced r
  · have hNN (i : Fin (k + 1)) : P i = N i := hB i
    simp only [hB, ite_true, hNN, Finset.prod_const, Finset.card_univ, Fintype.card_fin, z]
  · have hN' : ∃ i, P i ≠ N i := not_forall.mp hB
    obtain ⟨i, hi⟩ := hN'
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), zero_mul, ite_eq_right hB]

set_option maxHeartbeats 8500000 in
theorem ofReal_trace_re_coeff_crossoverFrameChartActionPolynomial_three_eq_balanced_sum
    {k : ℕ} (q : ℝ) (p : X[k] × X[k]) :
    (((crossoverFrameChartActionPolynomial q p.2 p.1).coeff 3).trace.re : ℂ) =
      ∑ b : R[k], if crossoverFrameCubicBalanced (crossoverFrameCubicComplexIndex b) then
        crossoverFrameCubicComplexWeight k q b *
          crossoverFrameCubicComplexMonomial (crossoverFrameCubicComplexIndex b) p else 0 := by
  let B (z : X[k] × X[k]) : ℂ := ((crossoverFrameChartActionPolynomial q z.2 z.1).coeff 3).trace.re
  let T (a : Fin (k + 1) → Fin 4) := crossoverAdjacentFramePhaseTwist (fun i ↦ Complex.I ^ (a i).val) p
  have hB (a : Fin (k + 1) → Fin 4) : B (T a) = B p :=
    congrArg Complex.ofReal (trace_re_coeff_crossoverFrameChartActionPolynomial_phaseTwist
      (fun i ↦ Complex.I ^ (a i).val) (fun i ↦ complex_I_pow_mul_conj _) q p.2 p.1 3)
  have hM (a : Fin (k + 1) → Fin 4) : B (T a) = ∑ b : R[k], crossoverFrameCubicComplexWeight k q b *
      crossoverFrameCubicComplexMonomial (crossoverFrameCubicComplexIndex b) (T a) :=
    ofReal_trace_re_coeff_crossoverFrameChartActionPolynomial_three_eq_complex_sum q (T a)
  have h : ((4 : ℂ) ^ (k + 1)) * B p = ∑ a : Fin (k + 1) → Fin 4, B (T a) := by
    simp only [hB, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
  apply mul_left_cancel₀ (pow_ne_zero (k + 1) (by norm_num : (4 : ℂ) ≠ 0))
  change (4 : ℂ) ^ (k + 1) * B p = _
  rw [h]
  simp_rw [hM]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  unfold T
  simp_rw [sum_crossoverFrameCubicComplexMonomial_phaseTwist]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs <;> ring

end NHBandPoisson
