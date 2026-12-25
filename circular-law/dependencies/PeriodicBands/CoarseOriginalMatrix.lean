module

public import PeriodicBands.CoarseBlockOutsideData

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

def coarseOriginalMatrix {Ω : Type*} (w : ℕ) (θ : ℕ → Fin w → Fin w → ℝ) :
    (r : ℕ) → (Ω → CoarseBlockOutsideData w r) → CoarseBlockSamples Ω w r →
      Matrix (CoarseBlockIndex w r) (CoarseBlockIndex w r) ℂ
  | 0, _, _ => 0
  | r + 1, off, z =>
      let ω := coarseOutside w r z.1
      Matrix.fromBlocks (coarseOriginalMatrix w θ r (fun x => (off x).1) z.1)
        (off ω).2.1 (off ω).2.2.1 (originalRectangularNoise (θ r) z.2 + (off ω).2.2.2)

theorem coarseOriginalMatrix_zero {Ω : Type*} (w : ℕ) (θ : ℕ → Fin w → Fin w → ℝ)
    (off : Ω → CoarseBlockOutsideData w 0) (z : CoarseBlockSamples Ω w 0) :
    coarseOriginalMatrix w θ 0 off z = 0 := rfl

theorem coarseOriginalMatrix_succ {Ω : Type*} (w r : ℕ) (θ : ℕ → Fin w → Fin w → ℝ)
    (off : Ω → CoarseBlockOutsideData w (r + 1)) (z : CoarseBlockSamples Ω w (r + 1)) :
    coarseOriginalMatrix w θ (r + 1) off z =
      Matrix.fromBlocks (coarseOriginalMatrix w θ r (fun x => (off x).1) z.1)
        (off (coarseOutside w r z.1)).2.1 (off (coarseOutside w r z.1)).2.2.1
        (originalRectangularNoise (θ r) z.2 + (off (coarseOutside w r z.1)).2.2.2) := rfl

theorem coarseOriginalMatrix_measurable {Ω : Type*} [MeasurableSpace Ω]
    (w : ℕ) (θ : ℕ → Fin w → Fin w → ℝ) (r : ℕ)
    (off : Ω → CoarseBlockOutsideData w r) (hOff : Measurable off) :
    Measurable (coarseOriginalMatrix w θ r off) := by
  induction r with
  | zero => exact measurable_const
  | succ r ih =>
      have hPrefix := ih (fun x => (off x).1) hOff.fst
      have hData : Measurable (fun z : CoarseBlockSamples Ω w (r + 1) =>
          off (coarseOutside w r z.1)) :=
        hOff.comp ((coarseOutside_measurable (Ω := Ω) w r).comp measurable_fst)
      have hNoise : Continuous (originalRectangularNoise (θ r)) := by
        unfold originalRectangularNoise
        fun_prop
      exact matrix_fromBlocks_measurable _ _ _ _ (hPrefix.comp measurable_fst)
        hData.snd.fst hData.snd.snd.fst
        ((hNoise.measurable.comp measurable_snd).add hData.snd.snd.snd)

end PeriodicBands
