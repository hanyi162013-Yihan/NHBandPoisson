module

public import PeriodicBands.SplitBoundarySecondMoment
public import PeriodicBands.SplitTrajectoryBoundary
public import PeriodicBands.FiniteClearedWordEnergy

/-! # Exact boundary averaging of the literal scalar recurrence completion gives the actual cleared exterior energy -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory BernoulliLinearAlgebra
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2800000

def scalarOriginalBoundaryCompletion {w n m r : ℕ}
    (a : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ)
    (e : Fin (2 * w) ≃ (Fin m ⊕ Fin r))
    (p : (Fin m → Fin (2 * w) → ℝ) × (Fin r → Fin (2 * w) → ℝ)) :
    Matrix (Fin (2 * w) ⊕ Fin n) (Fin (2 * w) ⊕ Fin n) ℂ :=
  scalarBoundaryCompletionMatrix a z ((scalarSplitBoundary (n := n)
    (originalRectangularNoise (fun _ _ => 1) p.1)
    (originalRectangularNoise (fun _ _ => 1) p.2)).submatrix e id)

theorem scalar_original_boundary_completion_norm_sq {w n m r : ℕ} (hw : 0 < w)
    (a : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ)
    (hβ : ∀ t, a t ⟨2 * w, by omega⟩ ≠ 0)
    (e : Fin (2 * w) ≃ (Fin m ⊕ Fin r))
    (p : (Fin m → Fin (2 * w) → ℝ) × (Fin r → Fin (2 * w) → ℝ)) :
    ‖(scalarOriginalBoundaryCompletion a z e p).det‖ ^ 2 =
      (∏ t, ‖a t ⟨2 * w, by omega⟩‖ ^ 2) *
        ‖((Matrix.fromRows (originalRectangularNoise (fun _ _ => 1) p.1)
          (originalRectangularNoise (fun _ _ => 1) p.2 * scalarWordPrefix (scalarFiniteRowAt a) z n)).submatrix e id).det‖ ^ 2 := by
  rw [scalarOriginalBoundaryCompletion, scalar_split_boundary_completion_determinant hw a z hβ,
    norm_mul, mul_pow, norm_prod, Finset.prod_pow]

theorem scalar_original_boundary_completion_second_moment_D220 {w n m r : ℕ} (hw : 0 < w)
    (a : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ)
    (hβ : ∀ t, a t ⟨2 * w, by omega⟩ ≠ 0)
    (h : r + m = Fintype.card (Fin (2 * w)))
    (e : Fin (2 * w) ≃ (Fin m ⊕ Fin r))
    (lawsX : Fin m → Fin (2 * w) → RealEntryLaw)
    (lawsY : Fin r → Fin (2 * w) → RealEntryLaw) :
    let μ := (Measure.pi (fun i => Measure.pi (fun k => (lawsX i k).law))).prod
      (Measure.pi (fun j => Measure.pi (fun k => (lawsY j k).law)))
    Integrable (fun p => ‖(scalarOriginalBoundaryCompletion a z e p).det‖ ^ 2) μ ∧
      (∫ p, ‖(scalarOriginalBoundaryCompletion a z e p).det‖ ^ 2 ∂μ) =
        boundaryMinorCovarianceConstant m r (2 * w) *
          EllipticLaw.matrixFrobeniusSq (scalarClearedWordPrefix (scalarFiniteRowAt a) z r n) := by
  dsimp only
  simp_rw [scalar_original_boundary_completion_norm_sq hw a z hβ e]
  have hMoment := original_split_boundary_second_moment h e (scalarWordPrefix (scalarFiniteRowAt a) z n) lawsX lawsY
  refine ⟨hMoment.1.const_mul _, ?_⟩
  rw [integral_const_mul, hMoment.2, finite_cleared_word_energy_factorization]
  ring

end PeriodicBands
