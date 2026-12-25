module

public import NHBandPoisson.CrossoverSourceScalarContraction
public import NHBandPoisson.CrossoverComplexFilteredSumMoments

/-! On any arc of the finite Gaussian reference ring, centered
products of two adjacent Hermitian increments have a second moment
linear in the number of sites. Their exact mean is scalar. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "P" => F × F

theorem crossoverCompactFrobeniusCoordinates_eq_sum_basis (x : P → ℝ) :
    crossoverCompactFrobeniusCoordinates k x =
      ∑ p : P, (x p : ℂ) • crossoverCompactHermitianBasis k p := by
  have h : x = ∑ p : P, x p • (Pi.single p 1 : P → ℝ) := by
    ext q
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [map_smul]
  rfl

def crossoverSourceFilteredHermitian {L : ℕ} (T : Finset ℕ) (w : ℕ → ℝ)
    (x : Fin L × P → ℝ) (i : Fin L) : M :=
  crossoverCompactFrobeniusCoordinates k
    (crossoverFilteredCoordinate (finRotate L).symm T w x i)

set_option maxHeartbeats 2600000 in
theorem integrable_and_integral_norm_sq_crossoverSource_quadratic_subarc
    {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1 - δ)
    {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin (n + 1))) (r s : Fin 2) (a b : F) :
    let L := n + 1
    let e := (finRotate L).symm
    let T := Finset.range L
    let w := crossoverScalarARWeight q L
    let v := crossoverAdjacentCovarianceMatrix (crossoverScalarFilterVariance L w)
      (crossoverScalarFilterAdjacentCovariance L w)
    let μ := Measure.pi (fun _ : Fin L × P ↦ gaussianReal 0 1)
    let G (x : Fin L × P → ℝ) (i : Fin L) := crossoverSourceFilteredHermitian T w x i
    let H (x : Fin L × P → ℝ) := ∑ i ∈ S,
      (G x ((e ^ r.val) i) * G x ((e ^ s.val) i) - ((v r s : ℂ) * (k : ℂ)) • (1 : M)) a b
    let C := (Fintype.card (P × P) : ℝ) *
      (∑ j : P × P, ‖(crossoverCompactHermitianBasis k j.1 * crossoverCompactHermitianBasis k j.2) a b‖^2) *
      (crossoverCyclicMonomialVarianceBound 2 * (12 / δ^2)^4)
    Integrable (fun x ↦ ‖H x‖^2) μ ∧ (∫ x, ‖H x‖^2 ∂μ) ≤ (S.card : ℝ) * C := by
  intro L e T w v μ G H C
  let lag : Fin 2 → ℕ := ![r.val, s.val]
  let ind (j : P × P) : Fin 2 → P := ![j.1, j.2]
  let B := crossoverCompactHermitianBasis k
  let c (j : P × P) := (B j.1 * B j.2) a b
  let g (j : P × P) (i : Fin L) (x : Fin L × P → ℝ) :=
    crossoverCenteredFilteredCoordinateMonomial e T w lag (ind j) i x
  let f (j : P × P) (x : Fin L × P → ℝ) := ∑ i ∈ S, g j i x
  have hMean (i : Fin L) (p q : P) :
      ((crossoverFilteredCoordinateMonomialMean e T w lag ![p,q] i : ℝ) : ℂ) =
        if p = q then (v r s : ℂ) else 0 := by
    rw [show crossoverFilteredCoordinateMonomialMean e T w lag ![p,q] i =
      crossoverAdjacentFrameCovariance P (crossoverScalarFilterVariance L w)
        (crossoverScalarFilterAdjacentCovariance L w) (p,r) (q,s) from
          crossoverFilteredCoordinateMonomialMean_pair hq hδ hδ' hBulk hn i (p,r) (q,s)]
    by_cases hp : p = q <;> simp [hp, crossoverAdjacentFrameCovariance, v, crossoverAdjacentCovarianceMatrix]
  have hCenter (i : Fin L) :
      (∑ p : P, ∑ q : P, ((crossoverFilteredCoordinateMonomialMean e T w lag ![p,q] i : ℝ) : ℂ) •
        (B p * B q)) = ((v r s : ℂ) * (k : ℂ)) • (1 : M) :=
    crossoverSourceFrobeniusCovariance_contraction _ _ (hMean i)
  have hEntry (i : Fin L) (x : Fin L × P → ℝ) :
      (G x ((e ^ r.val) i) * G x ((e ^ s.val) i) - ((v r s : ℂ) * (k : ℂ)) • (1 : M)) a b =
        ∑ j : P × P, c j * (g j i x : ℂ) := by
    rw [← hCenter i]
    have hG (j : Fin L) : G x j = ∑ p : P, (crossoverFilteredCoordinate e T w x j p : ℂ) • B p :=
      crossoverCompactFrobeniusCoordinates_eq_sum_basis _
    rw [hG, hG, Matrix.sum_mul]
    simp only [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    simp_rw [← Finset.sum_sub_distrib]
    rw [show (∑ j : P × P, c j * (g j i x : ℂ)) =
      (∑ p : P, ∑ q : P, c (p,q) * (g (p,q) i x : ℂ)) from Fintype.sum_prod_type _]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    have hProd := crossoverCenteredFilteredCoordinateMonomial_eq_product_sub_mean e T w lag
      (ind (p,q)) i x
    rw [Fin.prod_univ_two] at hProd
    change g (p,q) i x = _ at hProd
    rw [hProd]
    dsimp only [c, lag, ind]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  have hF (x : Fin L × P → ℝ) : H x = ∑ j : P × P, c j * (f j x : ℂ) := by
    unfold H
    simp_rw [hEntry]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp only [f, Complex.ofReal_sum, Finset.mul_sum]
  have hMeas (j : P × P) : Measurable (f j) := by
    unfold f g
    apply Finset.measurable_sum
    intro i _
    rw [show crossoverCenteredFilteredCoordinateMonomial e T w lag (ind j) i =
      (fun x ↦ (∏ a, crossoverFilteredCoordinate e T w x ((e ^ lag a) i) (ind j a)) -
        crossoverFilteredCoordinateMonomialMean e T w lag (ind j) i) from
        funext (crossoverCenteredFilteredCoordinateMonomial_eq_product_sub_mean e T w lag (ind j) i)]
    unfold crossoverFilteredCoordinate crossoverFilteredInnovation
    fun_prop
  have hIntegrable (j : P × P) : Integrable (fun x ↦ (f j x)^2) μ := by
    unfold f g
    simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j' _ ↦
      integrable_crossoverCenteredFilteredCoordinateMonomial_mul e T w lag lag (ind j) (ind j) i j'
  have hMoment (j : P × P) :
      (∫ x, (f j x)^2 ∂μ) ≤ (S.card : ℝ) *
        (crossoverCyclicMonomialVarianceBound 2 * (12 / δ^2)^4) := by
    have hBound := integral_sq_crossoverCenteredFilteredCoordinatePolynomialSum_le (Finset.univ : Finset Unit)
      e T w (fun _ ↦ lag) (fun _ ↦ ind j) (fun _ ↦ 1) S
    have h₀ : (∫ x, (f j x)^2 ∂μ) ≤
        (S.card : ℝ) * crossoverCyclicMonomialVarianceBound 2 * (∑ j ∈ T, |w j|)^4 := by
      simpa [f,g, μ, ← pow_mul] using hBound
    have hW : (∑ j ∈ T, |w j|) ≤ 12 / δ^2 := by
      simpa only [Nat.Ico_zero_eq_range, pow_zero, one_mul, mul_one, L, T, w] using
        (sum_abs_crossoverScalarARWeight_tail_le hq hδ hδ' hBulk (Nat.succ_pos n) (Nat.zero_le L))
    refine h₀.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hW _)
      (mul_nonneg (Nat.cast_nonneg _) (crossoverCyclicMonomialVarianceBound_nonneg _))
  simp_rw [hF]
  obtain ⟨hI,hM⟩ := integrable_and_integral_norm_sq_crossoverComplexRealSum c f hMeas hIntegrable hMoment
  exact ⟨hI, hM.trans_eq (by unfold C c; ring)⟩

end NHBandPoisson
