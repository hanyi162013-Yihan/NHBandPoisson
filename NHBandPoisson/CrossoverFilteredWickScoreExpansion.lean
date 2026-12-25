module

public import NHBandPoisson.CrossoverComplexWickExpansion
public import NHBandPoisson.CrossoverFilteredWickContraction
public import NHBandPoisson.CrossoverFilteredCubicDiagonalLimit

/-! The positive Wick cubic has an exact expansion into Wick triples
of independent real innovations with cyclically translated sites. -/

@[expose] public noncomputable section

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent (k+1)
local notation "A[" k "]" => Fin 2 × K[k]
local notation "U[" k "," L "]" => Fin L × K[k] → ℝ

set_option maxHeartbeats 3400000 in
theorem crossoverFilteredOrientedCubicWick_eq_innovation_sum {k n : ℕ}
    {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1 - δ)
    (hn : 1 ≤ n) (r : Fin 3 → A[k]) (x : U[k,n+1]) (i : Fin (n+1)) :
    let L := n+1
    let e := (finRotate L).symm
    let T := Finset.range L
    let w := crossoverScalarARWeight q L
    let y := crossoverFilteredFrameField T w x
    let c (a : Fin 3) := crossoverOrientedComponentRealWeight (r a).2
    let p (a : Fin 3) := crossoverOrientedComponentRealLabel (r a).2
    let u (a : Fin 3) (b : Fin 2) (l : ℕ) := ((e^(l+(r a).1.val)) i, p a b)
    crossoverCubicWickMonomial (crossoverCubicAdjacentCovariance q L) r
      (fun a ↦ crossoverCubicLocalComponent y i (r a)) =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c₀ : Fin 2, c 0 a * c 1 b * c 2 c₀ *
        ((∑ j ∈ T ×ˢ (T ×ˢ T), w j.1 * w j.2.1 * w j.2.2 *
          crossoverWickTriple ![u 0 a j.1, u 1 b j.2.1, u 2 c₀ j.2.2] x : ℝ) : ℂ) := by
  intro L e T w y c p u
  let v := crossoverScalarFilterVariance L w
  let s := crossoverScalarFilterAdjacentCovariance L w
  let z (a : Fin 3) (b : Fin 2) := ∑ j ∈ T, w j * x (u a b j)
  let C (a b : Fin 3) (j k : Fin 2) := crossoverInnovationContraction T w (u a j) (u b k)
  have hz (a : Fin 3) : crossoverCubicLocalComponent y i (r a) = ∑ b, c a b * (z a b : ℂ) := by
    rw [crossoverCubicLocalComponent_eq_filtered_real_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    unfold z u crossoverFilteredCoordinate crossoverFilteredInnovation
    simp only [pow_add, Equiv.Perm.mul_apply]
    rfl
  have hC (a b : Fin 3) :
      crossoverFrameComplexPairCovariance (crossoverCubicAdjacentCovariance q L) (r a) (r b) =
        ∑ j, ∑ k, c a j * c b k * (C a b j k : ℂ) := by
    change crossoverFrameComplexPairCovariance (crossoverAdjacentCovarianceMatrix v s) (r a) (r b) = _
    rw [crossoverFrameComplexPairCovariance_eq_real_covariance_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    have hP := crossoverFilteredCoordinateMonomialMean_pair hq hδ hδ' hBulk hn i
      (p a j, (r a).1) (p b t, (r b).1)
    have hQ := crossoverFilteredCoordinateMonomialMean_pair_eq_contraction e T w
      (r a).1.val (r b).1.val (p a j) (p b t) i
    have h : crossoverAdjacentFrameCovariance K[k] v s (p a j, (r a).1) (p b t, (r b).1) = C a b j t :=
      hP.symm.trans hQ
    change c a j * c b t *
      (crossoverAdjacentFrameCovariance K[k] v s (p a j, (r a).1) (p b t, (r b).1) : ℂ) = _
    rw [h]
  simp only [crossoverCubicWickMonomial, hz, hC]
  rw [crossoverCubic_linear_wickExpansion c (fun a b ↦ (z a b : ℂ)) (fun a b j k ↦ (C a b j k : ℂ))]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c₀ _ ↦ by
    rw [sum_crossoverWickTriple_innovations]
    simp only [C, z, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub]

end NHBandPoisson
