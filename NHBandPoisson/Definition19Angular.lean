module

public import NHBandPoisson.Definition19AngularPath
public import NHBandPoisson.CrossoverCenterRankTwoFormula

/-! The compact heat bridge lives on based unitary loops. Thus the
logarithmic lift and winding identity used in Definition 1.9 apply
simultaneously to every choice of anchor almost surely. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

local notation "Path[" k "]" => C(unitInterval, EuclideanSpace ℂ (Fin k × Fin k))

theorem definition19_loop_ae (j : ℕ) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ u ∂(crossoverCenterCompactBridge j hT : Measure Path[j+1]),
      u ∈ crossoverSourceCompactBasedLoopSet (j+1) :=
  ae_crossoverCenterCompactBridge_basedLoop j hT

theorem definition19_winding_ae (j : ℕ) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ u ∂(crossoverCenterCompactBridge j hT : Measure Path[j+1]),
      crossoverSourceCompactWindingSignTest (j+1) (j+1) u =
        (-1 : ℂ)^(((j+1 : ℕ) : ℤ) * definition19Winding u) ∧
      ∀ a : ComplexUnitary (Fin (j+1)), ∃ f : C(unitInterval, ℂ), f 0 = 0 ∧
        (∀ s : unitInterval, Complex.exp (f s) =
          (definition19Unitary a u s).val.det / (definition19Unitary a u 0).val.det) ∧
        f 1 = (definition19Winding u : ℂ) * (2 * Real.pi * Complex.I) := by
  filter_upwards [definition19_loop_ae j hT] with u hu
  exact ⟨definition19Winding_sign u hu, fun a ↦ definition19Winding_lift a u hu⟩

end NHBandPoisson

