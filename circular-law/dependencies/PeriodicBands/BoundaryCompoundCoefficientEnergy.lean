module

public import PeriodicBands.BoundaryDeterminantExpansion
public import EllipticLaw.Appendix.MatrixFrobeniusMoment

/-! # The actual boundary coefficient matrix has exactly the compound's Hilbert-Schmidt energy -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra Set.powersetCard
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

theorem boundary_compound_coefficient_energy {m r d : ℕ} (h : r + m = Fintype.card (Fin d))
    (e : Fin d ≃ (Fin m ⊕ Fin r)) (P : Matrix (Fin d) (Fin d) ℂ) :
    EllipticLaw.matrixFrobeniusSq (boundaryCompoundCoefficient h e P) =
      EllipticLaw.matrixFrobeniusSq (compound r P) := by
  unfold EllipticLaw.matrixFrobeniusSq
  simp only [boundaryCompoundCoefficient, norm_mul, boundary_coordinate_phase_norm, one_mul,
    compound_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J hJ
  exact Fintype.sum_equiv (Set.powersetCard.compl h)
    (fun I : Set.powersetCard (Fin d) m => ‖minor r P J (Set.powersetCard.compl h I)‖ ^ 2)
    (fun K : Set.powersetCard (Fin d) r => ‖minor r P J K‖ ^ 2) (fun I => rfl)

end PeriodicBands
