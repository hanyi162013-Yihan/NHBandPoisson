module

public import NHBandPoisson.CrossoverComplexFilteredSumMoments

/-! Real-coordinate expansions of the complex cyclic entry sum
and the centered cyclic pair sum. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent (k + 1)
local notation "A[" k "]" => Fin 2 × K[k]
local notation "U[" k "," L "]" => Fin L × K[k] → ℝ

theorem crossoverCubicLocalComponent_eq_filtered_real_sum {k L : ℕ}
    (T : Finset ℕ) (w : ℕ → ℝ) (x : U[k,L]) (i : Fin L) (a : A[k]) :
    crossoverCubicLocalComponent (crossoverFilteredFrameField T w x) i a =
      ∑ b : Fin 2, crossoverOrientedComponentRealWeight a.2 b *
        (crossoverFilteredCoordinate (finRotate L).symm T w x
          (((finRotate L).symm ^ a.1.val) i) (crossoverOrientedComponentRealLabel a.2 b) : ℂ) := by
  let z := crossoverAdjacentFrameGaussianReadout i (crossoverFilteredCoordinateFamily T w x)
  have h := crossoverAdjacentOrientedReadout_eq_real_sum a z
  unfold crossoverCubicLocalComponent
  rw [crossoverFrameAdjacentSitePerm_apply]
  change crossoverAdjacentOrientedReadout a z = _
  rw [← crossoverFrameAdjacentSite_eq_pow]
  exact h

theorem sum_crossoverFilteredCubicLocalComponent_eq_centered {k L : ℕ}
    (T : Finset ℕ) (w : ℕ → ℝ) (a : A[k]) (x : U[k,L]) :
    (∑ i, crossoverCubicLocalComponent (crossoverFilteredFrameField T w x) i a) =
      ∑ b : Fin 2, crossoverOrientedComponentRealWeight a.2 b *
        ((∑ i, crossoverCenteredFilteredCoordinateMonomial (finRotate L).symm T w
          ![a.1.val] ![crossoverOrientedComponentRealLabel a.2 b] i x : ℝ) : ℂ) := by
  simp only [crossoverCubicLocalComponent_eq_filtered_real_sum, Complex.ofReal_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [crossoverCenteredFilteredCoordinateMonomial_eq_product_sub_mean, crossoverFilteredCoordinateMonomialMean_one,
      sub_zero, Fin.prod_univ_one]
    rfl

set_option maxHeartbeats 3000000 in
theorem sum_crossoverFilteredCubicLocalPair_eq_centered {k n : ℕ}
    {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1 - δ)
    (hn : 1 ≤ n) (a b : A[k]) (x : U[k,n+1]) :
    let L := n + 1
    let e := (finRotate L).symm
    let T := Finset.range L
    let w := crossoverScalarARWeight q L
    let y := crossoverFilteredFrameField T w x
    let v := crossoverAdjacentCovarianceMatrix (crossoverScalarFilterVariance L w) (crossoverScalarFilterAdjacentCovariance L w)
    (∑ i, (crossoverCubicLocalComponent y i a * crossoverCubicLocalComponent y i b -
      crossoverFrameComplexPairCovariance v a b)) =
      ∑ p : Fin 2 × Fin 2, (crossoverOrientedComponentRealWeight a.2 p.1 * crossoverOrientedComponentRealWeight b.2 p.2) *
        ((∑ i, crossoverCenteredFilteredCoordinateMonomial e T w ![a.1.val, b.1.val]
          ![crossoverOrientedComponentRealLabel a.2 p.1, crossoverOrientedComponentRealLabel b.2 p.2] i x : ℝ) : ℂ) := by
  intro L e T w y v
  let A (s : Fin 2) := (crossoverOrientedComponentRealLabel a.2 s, a.1)
  let B (s : Fin 2) := (crossoverOrientedComponentRealLabel b.2 s, b.1)
  let c (p : Fin 2 × Fin 2) := crossoverOrientedComponentRealWeight a.2 p.1 * crossoverOrientedComponentRealWeight b.2 p.2
  let M (p : Fin 2 × Fin 2) (i : Fin L) :=
    crossoverCenteredFilteredCoordinateMonomial e T w ![a.1.val, b.1.val] ![(A p.1).1, (B p.2).1] i x
  let F (p : Fin 2 × Fin 2) (i : Fin L) :=
    crossoverFilteredCoordinate e T w x ((e ^ a.1.val) i) (A p.1).1 *
    crossoverFilteredCoordinate e T w x ((e ^ b.1.val) i) (B p.2).1
  let D (p : Fin 2 × Fin 2) : ℝ := if (A p.1).1 = (B p.2).1 then v a.1 b.1 else 0
  have hM (p : Fin 2 × Fin 2) (i : Fin L) : M p i = F p i - D p := by
    unfold M
    rw [crossoverCenteredFilteredCoordinateMonomial_eq_product_sub_mean, Fin.prod_univ_two]
    have hp := crossoverFilteredCoordinateMonomialMean_pair hq hδ hδ' hBulk hn i (A p.1) (B p.2)
    change crossoverFilteredCoordinateMonomialMean e T w ![a.1.val, b.1.val] ![(A p.1).1, (B p.2).1] i = D p at hp
    rw [hp]
    rfl
  have hC : (∑ p, c p * (D p : ℂ)) = crossoverFrameComplexPairCovariance v a b := by
    have h (p : Fin 2 × Fin 2) : c p * (D p : ℂ) =
        (v a.1 b.1 : ℂ) * (c p * (if (A p.1).1 = (B p.2).1 then 1 else 0)) := by
      by_cases hp : (A p.1).1 = (B p.2).1
      · simp only [D, hp, ite_true, mul_one]
        ring
      · simp [D, hp]
    simp only [h, ← Finset.mul_sum, crossoverFrameComplexPairCovariance]
    congr 1
    rw [Fintype.sum_prod_type]
    exact crossoverOriented_real_covariance_match a.2 b.2
  have hP (i : Fin L) : crossoverCubicLocalComponent y i a * crossoverCubicLocalComponent y i b =
      ∑ p, c p * (F p i : ℂ) := by
    unfold y
    rw [crossoverCubicLocalComponent_eq_filtered_real_sum, crossoverCubicLocalComponent_eq_filtered_real_sum,
      Fintype.sum_prod_type, Finset.sum_mul]
    simp only [Finset.mul_sum, c, F, Complex.ofReal_mul, A, B, e]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun s _ ↦ mul_mul_mul_comm _ _ _ _
  change (∑ i, (crossoverCubicLocalComponent y i a * crossoverCubicLocalComponent y i b -
     crossoverFrameComplexPairCovariance v a b)) = ∑ p, c p * ((∑ i, M p i : ℝ) : ℂ)
  simp only [hP, ← hC, ← Finset.sum_sub_distrib, ← mul_sub, ← Complex.ofReal_sub, ← hM]
  rw [Finset.sum_comm]
  simp only [Complex.ofReal_sum, Finset.mul_sum]
  rfl

end NHBandPoisson
