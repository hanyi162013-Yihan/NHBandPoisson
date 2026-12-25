module

public import PeriodicBands.VariableBlockOutsideData

/-! # The actual recursively assembled original-law block matrix

The exposed data contain the off-diagonal blocks and diagonal means.
Every diagonal noise square is sampled from its own original labels.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

def variableOriginalMatrix {Ω : Type*} (v : ℕ → ℕ) (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℝ) :
    (r : ℕ) → (Ω → VariableBlockOutsideData v r) → VariableBlockSamples Ω v r →
      Matrix (VariableBlockIndex v r) (VariableBlockIndex v r) ℂ
  | 0, _, _ => 0
  | r + 1, off, z =>
      let ω := variableOutside v r z.1
      Matrix.fromBlocks (variableOriginalMatrix v θ r (fun x => (off x).1) z.1)
        (off ω).2.1 (off ω).2.2.1 (originalRectangularNoise (θ r) z.2 + (off ω).2.2.2)

theorem variableOriginalMatrix_zero {Ω : Type*} (v : ℕ → ℕ) (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℝ)
    (off : Ω → VariableBlockOutsideData v 0) (z : VariableBlockSamples Ω v 0) :
    variableOriginalMatrix v θ 0 off z = 0 := rfl

theorem variableOriginalMatrix_succ {Ω : Type*} (v : ℕ → ℕ) (r : ℕ) (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℝ)
    (off : Ω → VariableBlockOutsideData v (r + 1)) (z : VariableBlockSamples Ω v (r + 1)) :
    variableOriginalMatrix v θ (r + 1) off z =
      Matrix.fromBlocks (variableOriginalMatrix v θ r (fun x => (off x).1) z.1)
        (off (variableOutside v r z.1)).2.1 (off (variableOutside v r z.1)).2.2.1
        (originalRectangularNoise (θ r) z.2 + (off (variableOutside v r z.1)).2.2.2) := rfl

theorem variableOriginalMatrix_measurable {Ω : Type*} [MeasurableSpace Ω]
    (v : ℕ → ℕ) (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℝ) (r : ℕ)
    (off : Ω → VariableBlockOutsideData v r) (hOff : Measurable off) :
    Measurable (variableOriginalMatrix v θ r off) := by
  induction r with
  | zero => exact measurable_const
  | succ r ih =>
      have hPrefix := ih (fun x => (off x).1) hOff.fst
      have hData : Measurable (fun z : VariableBlockSamples Ω v (r + 1) =>
          off (variableOutside v r z.1)) :=
        hOff.comp ((variableOutside_measurable (Ω := Ω) v r).comp measurable_fst)
      have hNoise : Continuous (originalRectangularNoise (θ r)) := by
        unfold originalRectangularNoise
        fun_prop
      exact matrix_fromBlocks_measurable _ _ _ _ (hPrefix.comp measurable_fst)
        hData.snd.fst hData.snd.snd.fst
        ((hNoise.measurable.comp measurable_snd).add hData.snd.snd.snd)

end PeriodicBands
