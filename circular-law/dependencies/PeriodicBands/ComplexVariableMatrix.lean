module

public import PeriodicBands.ComplexVariableBlockSampling

public import PeriodicBands.VariableBlockOutsideData

/-! # The actual recursively assembled original-law block matrix

The exposed data contain the off-diagonal blocks and diagonal means.
Every diagonal noise square is sampled from its own original labels.
-/

@[expose] public section
noncomputable section
open EllipticLaw.Section4
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

def complexVariableMatrix {Ω : Type*} (v : ℕ → ℕ) (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℂ) :
    (r : ℕ) → (Ω → VariableBlockOutsideData v r) → ComplexVariableBlockSamples Ω v r →
      Matrix (VariableBlockIndex v r) (VariableBlockIndex v r) ℂ
  | 0, _, _ => 0
  | r + 1, off, z =>
      let ω := complexVariableOutside v r z.1
      Matrix.fromBlocks (complexVariableMatrix v θ r (fun x => (off x).1) z.1)
        (off ω).2.1 (off ω).2.2.1 (complexRectangularNoise (θ r) z.2 + (off ω).2.2.2)

theorem complexVariableMatrix_zero {Ω : Type*} (v : ℕ → ℕ) (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℂ)
    (off : Ω → VariableBlockOutsideData v 0) (z : ComplexVariableBlockSamples Ω v 0) :
    complexVariableMatrix v θ 0 off z = 0 := rfl

theorem complexVariableMatrix_succ {Ω : Type*} (v : ℕ → ℕ) (r : ℕ) (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℂ)
    (off : Ω → VariableBlockOutsideData v (r + 1)) (z : ComplexVariableBlockSamples Ω v (r + 1)) :
    complexVariableMatrix v θ (r + 1) off z =
      Matrix.fromBlocks (complexVariableMatrix v θ r (fun x => (off x).1) z.1)
        (off (complexVariableOutside v r z.1)).2.1 (off (complexVariableOutside v r z.1)).2.2.1
        (complexRectangularNoise (θ r) z.2 + (off (complexVariableOutside v r z.1)).2.2.2) := rfl

theorem complexVariableMatrix_measurable {Ω : Type*} [MeasurableSpace Ω]
    (v : ℕ → ℕ) (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℂ) (r : ℕ)
    (off : Ω → VariableBlockOutsideData v r) (hOff : Measurable off) :
    Measurable (complexVariableMatrix v θ r off) := by
  induction r with
  | zero => exact measurable_const
  | succ r ih =>
      have hPrefix := ih (fun x => (off x).1) hOff.fst
      have hData : Measurable (fun z : ComplexVariableBlockSamples Ω v (r + 1) =>
          off (complexVariableOutside v r z.1)) :=
        hOff.comp ((complexVariableOutside_measurable (Ω := Ω) v r).comp measurable_fst)
      have hNoise : Continuous (complexRectangularNoise (θ r)) := by
        unfold complexRectangularNoise
        fun_prop
      exact matrix_fromBlocks_measurable _ _ _ _ (hPrefix.comp measurable_fst)
        hData.snd.fst hData.snd.snd.fst
        ((hNoise.measurable.comp measurable_snd).add hData.snd.snd.snd)

end PeriodicBands
