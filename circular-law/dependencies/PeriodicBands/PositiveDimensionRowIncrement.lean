module

public import PeriodicBands.SingleRowEndpointVolumeBound

/-! # The row increment bounds in every positive state dimension -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2000000

def frameCoordinateCovector {d r : ℕ} (Q : Matrix (Fin d) (Fin r) ℂ) (i : Fin d) : EuclideanSpace ℂ (Fin r) :=
  WithLp.toLp 2 (Q.conjTranspose *ᵥ (Pi.single i (1 : ℂ)))

theorem positive_dimension_row_increment {d r : ℕ} (hd : 0 < d) (a : Fin d → ℂ) (β : ℂ) (hβ : β ≠ 0)
    (Q : Matrix (Fin d) (Fin r) ℂ) (hQ : Q.conjTranspose * Q = 1) :
    ‖(β • compound r (oneRowCompanion a β)).toEuclideanLin (frameExteriorVector Q)‖ ^ 2 =
      (1 - ‖frameCoordinateCovector Q ⟨0, hd⟩‖ ^ 2) * ‖β‖ ^ 2 +
        (1 - ‖frameCoordinateCovector Q ⟨0, hd⟩‖ ^ 2) * ‖frameRowCovector Q a‖ ^ 2 +
          ‖inner ℂ (frameCoordinateCovector Q ⟨0, hd⟩) (frameRowCovector Q a)‖ ^ 2 := by
  cases d with
  | zero => omega
  | succ n => exact one_row_cleared_frame_increment a β hβ Q hQ

theorem positive_dimension_row_energy_upper {d r : ℕ} (hd : 0 < d) (a : Fin d → ℂ) (β : ℂ) (hβ : β ≠ 0)
    (Q : Matrix (Fin d) (Fin r) ℂ) (hQ : Q.conjTranspose * Q = 1) :
    ‖(β • compound r (oneRowCompanion a β)).toEuclideanLin (frameExteriorVector Q)‖ ^ 2 ≤ ‖β‖ ^ 2 + ∑ i, ‖a i‖ ^ 2 := by
  cases d with
  | zero => omega
  | succ n => exact one_row_frame_increment_energy_upper a β hβ Q hQ

theorem positive_dimension_row_endpoint_lower {d r : ℕ} (hd : 0 < d) (a : Fin d → ℂ) (β : ℂ) (hβ : β ≠ 0)
    (Q : Matrix (Fin d) (Fin r) ℂ) (hQ : Q.conjTranspose * Q = 1) :
    ‖a ⟨0, hd⟩‖ ^ 2 * ‖β‖ ^ 2 ≤ (‖β‖ ^ 2 + ∑ i, ‖a i‖ ^ 2) *
      ‖(β • compound r (oneRowCompanion a β)).toEuclideanLin (frameExteriorVector Q)‖ ^ 2 := by
  cases d with
  | zero => omega
  | succ n => exact one_row_frame_endpoint_energy_lower a β hβ Q hQ

end PeriodicBands
