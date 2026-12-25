module

public import NHBandPoisson.CrossoverCubicWickCharge
public import NHBandPoisson.CrossoverDriverDiagonalMean

/-! For every balanced cubic, centering the diagonal by its site average
removes its degree-one Gaussian contractions. The exact remainder
consists of centered quadratic sums and terms with multiple means. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

local notation "C[" k "]" => GinibreHermitianComponent (k + 1)
local notation "A[" k "]" => Fin 3 → Fin 2 × C[k]
local notation "F[" k "," L "]" => Fin L → HermitianMatrixCoordinates (k + 1)

def crossoverCubicDiagonalMean {k L : ℕ} (y : F[k,L]) : C[k] → ℂ
  | .inl d => ((∑ j, (y j).1 d) / (L : ℝ) : ℝ)
  | .inr _ => 0

def crossoverCubicLocalComponent {k L : ℕ} (y : F[k,L]) (i : Fin L) (a : Fin 2 × C[k]) : ℂ :=
  crossoverFrameComplexComponent (y (crossoverFrameAdjacentSitePerm L a.1 i)) a.2

theorem crossoverCubicLocalComponent_subtractDiagonalMean {k L : ℕ} (y : F[k,L])
    (i : Fin L) (a : Fin 2 × C[k]) :
    crossoverCubicLocalComponent (crossoverFrameSubtractDiagonalMean y) i a =
      crossoverCubicLocalComponent y i a - crossoverCubicDiagonalMean y a.2 := by
  rcases a with ⟨s, a | (a | a)⟩ <;>
    simp [crossoverCubicLocalComponent, crossoverCubicDiagonalMean,
      crossoverFrameSubtractDiagonalMean, crossoverFrameComplexComponent]

theorem sum_crossoverCubicLocalComponent_eq_diagonalMean {k L : ℕ} (hL : 0 < L) (y : F[k,L])
    (a : Fin 2 × C[k]) (ha : ∃ d, a.2 = .inl d) :
    (∑ i, crossoverCubicLocalComponent y i a) = (L : ℂ) * crossoverCubicDiagonalMean y a.2 := by
  rcases a with ⟨s, a⟩
  obtain ⟨d, rfl⟩ : ∃ d, a = .inl d := ha
  rw [show (∑ i, crossoverCubicLocalComponent y i (s, Sum.inl d)) =
    ∑ i, ((y i).1 d : ℂ) from Equiv.sum_comp (crossoverFrameAdjacentSitePerm L s) (fun i ↦ ((y i).1 d : ℂ))]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, crossoverCubicDiagonalMean, ← Complex.ofReal_mul]
  congr 1
  exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hL.ne')).symm

def crossoverCubicWickMonomial {k : ℕ} (v : Fin 2 → Fin 2 → ℝ) (r : A[k])
    (x : Fin 3 → ℂ) : ℂ :=
  x 0 * x 1 * x 2 -
    (crossoverFrameComplexPairCovariance v (r 0) (r 1) * x 2 +
     crossoverFrameComplexPairCovariance v (r 0) (r 2) * x 1 +
     crossoverFrameComplexPairCovariance v (r 1) (r 2) * x 0)

def crossoverCubicMeanError {k : ℕ} (v : Fin 2 → Fin 2 → ℝ) (r : A[k])
    (x m : Fin 3 → ℂ) : ℂ :=
  -(m 2 * (x 0 * x 1 - crossoverFrameComplexPairCovariance v (r 0) (r 1))) -
    m 1 * (x 0 * x 2 - crossoverFrameComplexPairCovariance v (r 0) (r 2)) -
    m 0 * (x 1 * x 2 - crossoverFrameComplexPairCovariance v (r 1) (r 2)) +
    (m 0 * m 1 * x 2 + m 0 * m 2 * x 1 + m 1 * m 2 * x 0) -
    m 0 * m 1 * m 2

set_option maxHeartbeats 5000000 in
theorem sum_crossoverCubicDiagonalProjection_eq_wick_add_error {k L : ℕ} (hL : 0 < L)
    (y : F[k,L]) (v : Fin 2 → Fin 2 → ℝ) (r : A[k]) (hr : crossoverFrameCubicBalanced r) :
    let x (i : Fin L) (d : Fin 3) := crossoverCubicLocalComponent y i (r d)
    let m (d : Fin 3) := crossoverCubicDiagonalMean y (r d).2
    (∑ i, ∏ d, crossoverCubicLocalComponent (crossoverFrameSubtractDiagonalMean y) i (r d)) =
      (∑ i, crossoverCubicWickMonomial v r (x i)) +
      (∑ i, crossoverCubicMeanError v r (x i) m) := by
  intro x m
  let C (a b : Fin 3) := crossoverFrameComplexPairCovariance v (r a) (r b)
  have hz (a b c : Fin 3) (h : C a b ≠ 0 → ∃ j, (r c).2 = .inl j) :
      (∑ i, C a b * (x i c - m c)) = 0 := by
    by_cases hC : C a b = 0
    · simp [hC]
    have hd := sum_crossoverCubicLocalComponent_eq_diagonalMean hL y (r c) (h hC)
    change (∑ i, x i c) = (L : ℂ) * m c at hd
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hd]
    simp
  have h01 : (∑ i, C 0 1 * (x i 2 - m 2)) = 0 :=
    hz 0 1 2 (crossoverFrameCubicBalanced_pairing_remaining_diagonal r hr v)
  have h02 : (∑ i, C 0 2 * (x i 1 - m 1)) = 0 := by
    apply hz
    let e := Equiv.swap (1 : Fin 3) 2
    have hs := (crossoverFrameCubicBalanced_comp_perm r e).2 hr
    simpa [e, C, Function.comp_apply, Equiv.swap_apply_def] using
      (crossoverFrameCubicBalanced_pairing_remaining_diagonal (r ∘ e) hs v)
  have h12 : (∑ i, C 1 2 * (x i 0 - m 0)) = 0 := by
    apply hz
    let e : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans (Equiv.swap 0 2)
    have hs := (crossoverFrameCubicBalanced_comp_perm r e).2 hr
    simpa [e, C, Function.comp_apply, Equiv.swap_apply_def] using
      (crossoverFrameCubicBalanced_pairing_remaining_diagonal (r ∘ e) hs v)
  have hp (i : Fin L) :
      (∏ d, crossoverCubicLocalComponent (crossoverFrameSubtractDiagonalMean y) i (r d)) =
        crossoverCubicWickMonomial v r (x i) + crossoverCubicMeanError v r (x i) m +
          C 0 1 * (x i 2 - m 2) + C 0 2 * (x i 1 - m 1) + C 1 2 * (x i 0 - m 0) := by
    simp only [crossoverCubicLocalComponent_subtractDiagonalMean, Fin.prod_univ_three,
      show ∀ d, crossoverCubicLocalComponent y i (r d) = x i d from fun _ ↦ rfl,
      show ∀ d, crossoverCubicDiagonalMean y (r d).2 = m d from fun _ ↦ rfl,
      crossoverCubicWickMonomial, crossoverCubicMeanError, C]
    ring
  simp only [hp, Finset.sum_add_distrib, h01, h02, h12, add_zero]

end NHBandPoisson
