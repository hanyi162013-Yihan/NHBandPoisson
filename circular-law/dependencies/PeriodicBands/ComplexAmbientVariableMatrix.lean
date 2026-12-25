module

public import PeriodicBands.ComplexVariableMatrix
public import PeriodicBands.ComplexAmbientBlockNormalization
public import PeriodicBands.VariableMatrixSpectralEvent

/-! # Fresh square normalization by the total matrix dimension

The change from 1/sqrt(w) to 1/sqrt(M) is an exact coefficient rescaling.
Comparable widths preserve uniform positive lower and upper weights.
-/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def complexAmbientVariableMatrix {Ω : Type*} (M : ℕ) (v : ℕ → ℕ)
    (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℂ) (r : ℕ)
    (off : Ω → VariableBlockOutsideData v r) : ComplexVariableBlockSamples Ω v r →
      Matrix (VariableBlockIndex v r) (VariableBlockIndex v r) ℂ :=
  complexVariableMatrix v (fun k => complexAmbientSquareWeights M (v k) (θ k)) r off

theorem complexAmbientVariableMatrix_succ {Ω : Type*} (M : ℕ) (v : ℕ → ℕ)
    (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℂ) (r : ℕ) (hM : 0 < M) (hw : 0 < v r)
    (off : Ω → VariableBlockOutsideData v (r + 1)) (z : ComplexVariableBlockSamples Ω v (r + 1)) :
    complexAmbientVariableMatrix M v θ (r + 1) off z =
      Matrix.fromBlocks (complexAmbientVariableMatrix M v θ r (fun x => (off x).1) z.1)
        (off (complexVariableOutside v r z.1)).2.1 (off (complexVariableOutside v r z.1)).2.2.1
        (ambientComplexSquareNoise M (θ r) z.2 + (off (complexVariableOutside v r z.1)).2.2.2) := by
  rw [complexAmbientVariableMatrix, complexVariableMatrix_succ,
    complex_noise_ambient_normalization hw hM]
  rfl

theorem complexVariableMatrix_cross_energy {Ω : Type*} (v : ℕ → ℕ)
    (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℂ) (r : ℕ)
    (off : Ω → VariableBlockOutsideData v r) (z : ComplexVariableBlockSamples Ω v r) :
    variableCrossEnergy v r (variableOutsideDataOfMatrix v r (complexVariableMatrix v θ r off z)) =
      variableCrossEnergy v r (off (complexVariableOutside v r z)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [complexVariableMatrix_succ, variableOutsideDataOfMatrix_fromBlocks]
      change variableCrossEnergy v r
          (variableOutsideDataOfMatrix v r (complexVariableMatrix v θ r (fun x => (off x).1) z.1)) + _ + _ = _
      rw [ih (fun x => (off x).1) z.1]
      rfl

theorem complex_variable_matrix_scale_ambient {Ω : Type*} (M : ℕ) (v : ℕ → ℕ)
    (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℂ) (r : ℕ)
    (off : Ω → VariableBlockOutsideData v r) (z : ComplexVariableBlockSamples Ω v r) :
    variableMatrixScale v r M (complexAmbientVariableMatrix M v θ r off z) =
      variableOutsideScale v r M off (complexVariableOutside v r z) := by
  unfold variableMatrixScale variableOutsideScale complexAmbientVariableMatrix
  rw [complexVariableMatrix_cross_energy]

end PeriodicBands
