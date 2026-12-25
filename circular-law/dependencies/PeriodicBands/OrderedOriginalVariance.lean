module

public import PeriodicBands.OriginalProductVariance
public import PeriodicBands.OriginalCoordinateSelection
public import Mathlib.Algebra.BigOperators.Fin

/-! # Independent-coordinate variance on an arbitrary finite original-label set -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

def orderedOriginalLabels {I : Type*} {N : ℕ} (e : Fin N ≃ I) (x : Fin N → ℝ) : I → ℝ :=
  fun i => x (e.symm i)

theorem orderedOriginalLabels_measurePreserving {I : Type*} [Fintype I] {N : ℕ}
    (laws : I → RealEntryLaw) (e : Fin N ≃ I) :
    MeasurePreserving (orderedOriginalLabels e) (Measure.pi (fun i => (laws (e i)).law))
      (Measure.pi (fun i => (laws i).law)) := by
  change MeasurePreserving (fun x : Fin N → ℝ => fun i => x (e.symm i))
    (Measure.pi (fun i => (laws (e i)).law)) (Measure.pi (fun i => (laws i).law))
  have h := independent_coordinate_restriction_measurePreserving
    (fun i : Fin N => (laws (e i)).law) e.symm e.symm.injective
  simpa only [Equiv.apply_symm_apply] using h

theorem orderedOriginalLabels_update {I : Type*} [DecidableEq I] {N : ℕ}
    (e : Fin N ≃ I) (x : Fin N → ℝ) (j : Fin N) (u : ℝ) :
    orderedOriginalLabels e (Function.update x j u) =
      Function.update (orderedOriginalLabels e x) (e j) u := by
  funext i
  by_cases hi : i = e j
  · subst i
    simp only [orderedOriginalLabels, Equiv.symm_apply_apply, Function.update_self]
  · have hSymm : e.symm i ≠ j := by
      intro h
      exact hi (by simpa only [Equiv.apply_symm_apply] using congrArg e h)
    simp only [orderedOriginalLabels, Function.update_of_ne hSymm, Function.update_of_ne hi]

def orderedCoordinateBound {I : Type*} {N : ℕ} (e : Fin N ≃ I) (b : I → ℝ) (k : ℕ) : ℝ :=
  if h : k < N then b (e ⟨k, h⟩) else 0

theorem orderedCoordinateBound_atFin {I : Type*} {N : ℕ} (e : Fin N ≃ I) (b : I → ℝ) (i : Fin N) :
    orderedCoordinateBound e b i.val = b (e i) := by simp only [orderedCoordinateBound, i.isLt, dite_true]

theorem orderedCoordinateBound_sum_square {I : Type*} [Fintype I] {N : ℕ}
    (e : Fin N ≃ I) (b : I → ℝ) :
    (∑ k ∈ Finset.range N, 4 * orderedCoordinateBound e b k ^ 2) = ∑ i, 4 * b i ^ 2 := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [orderedCoordinateBound_atFin]
  exact e.sum_comp (fun i => 4 * b i ^ 2)

theorem original_finite_product_variance_of_coordinate_lipschitz
    {I : Type*} [Fintype I] [DecidableEq I] {N : ℕ}
    (laws : I → RealEntryLaw) (e : Fin N ≃ I)
    {F : (I → ℝ) → ℝ} (hF : Measurable F)
    (hFib : ∀ k x, Integrable (fun y => F (orderedOriginalLabels e (fixedPrefix k x y)))
      (Measure.pi (fun i => (laws (e i)).law)))
    (b : I → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hLip : ∀ (i : I) (x : I → ℝ) (u v : ℝ),
      |F (Function.update x i u) - F (Function.update x i v)| ≤ b i * |u - v|) :
    variance F (Measure.pi (fun i => (laws i).law)) ≤ ∑ i, 4 * b i ^ 2 := by
  have hMP := orderedOriginalLabels_measurePreserving laws e
  let G := fun x : Fin N → ℝ => F (orderedOriginalLabels e x)
  have hG : Measurable G := hF.comp hMP.measurable
  have hBound : ∀ k < N, 0 ≤ orderedCoordinateBound e b k := by
    intro k hk
    rw [orderedCoordinateBound, dif_pos hk]
    exact hb _
  have hGLip : ∀ (i : Fin N) (x : Fin N → ℝ) (u v : ℝ),
      |G (Function.update x i u) - G (Function.update x i v)| ≤ orderedCoordinateBound e b i.val * |u - v| := by
    intro i x u v
    dsimp only [G]
    rw [orderedOriginalLabels_update, orderedOriginalLabels_update, orderedCoordinateBound_atFin]
    exact hLip (e i) (orderedOriginalLabels e x) u v
  have h := original_product_variance_of_coordinate_lipschitz (fun i => laws (e i)) hG hFib
    (orderedCoordinateBound e b) hBound hGLip
  rw [orderedCoordinateBound_sum_square] at h
  exact (hMP.variance_fun_comp hF.aemeasurable).symm.trans_le h

end PeriodicBands
