module

public import PeriodicBands.GaussianVectorBlockPolynomial

/-! # Freezing actual Gaussian groups preserves the Hilbert-valued multiaffine coefficient class -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory EllipticLaw
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

variable {N : ℕ} {α κ : Type*} [Fintype α] [Fintype κ]

theorem gaussian_vector_block_polynomial_freeze (k : Fin N → ℕ) (S T : Finset (Fin N))
    (c : α → κ → ℂ) (a : α → (i : Fin N) → Option (Fin (k i)) → ℂ)
    (x y : (i : Fin N) → EuclideanSpace ℝ (Fin (k i))) :
    gaussianVectorBlockPolynomial k S c a (freezeCoordinates T x y) =
      gaussianVectorBlockPolynomial k (S.filter (fun i => i ∉ T))
        (fun r h => c r h * ∏ i ∈ S.filter (fun i => i ∈ T),
          blockLinearCombination (fun _ => gaussianAffineFeature) (a r) i (x i)) a y := by
  ext h
  exact finiteBlockPolynomial_freeze (fun _ => gaussianAffineFeature) S T (fun r => c r h) a x y

theorem gaussian_group_fixedPrefix_eq_freeze (k : Fin N → ℕ) (j : ℕ)
    (x y : (i : Fin N) → EuclideanSpace ℝ (Fin (k i))) :
    fixedPrefix j x y = freezeCoordinates (Finset.univ.filter (fun i : Fin N => i.val < j)) x y := by
  funext i
  simp only [fixedPrefix, freezeCoordinates, Finset.mem_filter, Finset.mem_univ, true_and]

end PeriodicBands
