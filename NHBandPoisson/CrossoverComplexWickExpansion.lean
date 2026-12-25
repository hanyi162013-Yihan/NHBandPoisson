module

public import NHBandPoisson.CrossoverFilteredOrientedSum
public import NHBandPoisson.CrossoverWickTripleExpansion

/-! Expand the oriented Wick product into real Wick cubics while
keeping the same bilinear contractions in the two coordinate systems. -/

@[expose] public noncomputable section

namespace NHBandPoisson

theorem crossoverCubic_linear_wickExpansion {R : Type*} [CommRing R]
    (c x : Fin 3 → Fin 2 → R) (P : Fin 3 → Fin 3 → Fin 2 → Fin 2 → R) :
    let z (a : Fin 3) := ∑ r, c a r * x a r
    let C (a b : Fin 3) := ∑ r, ∑ s, c a r * c b s * P a b r s
    z 0 * z 1 * z 2 - (C 0 1 * z 2 + C 0 2 * z 1 + C 1 2 * z 0) =
      ∑ r : Fin 2, ∑ s : Fin 2, ∑ t : Fin 2, c 0 r * c 1 s * c 2 t *
        (x 0 r * x 1 s * x 2 t - (P 0 1 r s * x 2 t + P 0 2 r t * x 1 s + P 1 2 s t * x 0 r)) := by
  simp only [Fin.sum_univ_two]
  ring

theorem crossoverFrameComplexPairCovariance_eq_real_covariance_sum {k : ℕ} (v c : ℝ)
    (a b : Fin 2 × GinibreHermitianComponent k) :
    crossoverFrameComplexPairCovariance (crossoverAdjacentCovarianceMatrix v c) a b =
      ∑ r : Fin 2, ∑ s : Fin 2, crossoverOrientedComponentRealWeight a.2 r *
        crossoverOrientedComponentRealWeight b.2 s *
        (crossoverAdjacentFrameCovariance (GinibreHermitianComponent k) v c
          (crossoverOrientedComponentRealLabel a.2 r, a.1) (crossoverOrientedComponentRealLabel b.2 s, b.1) : ℂ) := by
  let V : ℂ := crossoverAdjacentCovarianceMatrix v c a.1 b.1
  let w := crossoverOrientedComponentRealWeight (k := k)
  let l := crossoverOrientedComponentRealLabel (k := k)
  let A := crossoverAdjacentFrameCovariance (GinibreHermitianComponent k) v c
  have h (r s : Fin 2) : w a.2 r * w b.2 s *
        (A (l a.2 r, a.1) (l b.2 s, b.1) : ℂ) =
      V * (w a.2 r * w b.2 s * (if l a.2 r = l b.2 s then 1 else 0)) := by
    change (_ : ℂ) * _ * ((if l a.2 r = l b.2 s then crossoverAdjacentCovarianceMatrix v c a.1 b.1 else 0 : ℝ) : ℂ) = _
    by_cases ha : l a.2 r = l b.2 s
    · simp only [ha, ite_true, V, mul_one]
      ring
    · simp [ha]
  change V * crossoverFrameComplexPairMatch a.2 b.2 =
    ∑ r : Fin 2, ∑ s : Fin 2, w a.2 r * w b.2 s * (A (l a.2 r, a.1) (l b.2 s, b.1) : ℂ)
  rw [← crossoverOriented_real_covariance_match, Finset.mul_sum]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ (h r s).symm

end NHBandPoisson
