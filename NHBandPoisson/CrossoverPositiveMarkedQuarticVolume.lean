module

public import NHBandPoisson.CrossoverSourcePositiveDefectRetainedVolume
public import NHBandPoisson.CrossoverPositiveMarkedQuarticLikelihood

/-! Completion of the retained tapered sector with an additional mark. -/

@[expose] public noncomputable section

open Matrix MeasureTheory WithLp
open scoped ENNReal BigOperators

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent (k+1)
local notation "G[" n "," D "]" => {i : Fin (n+1) // i ∉ insert (Fin.last n) D}

set_option maxHeartbeats 8800000 in
theorem lintegral_crossoverSourcePositiveDefectRetainedShiftWeight_completed_marked_le (k n : ℕ)
    (D : Finset (Fin (n+1))) (q c ε : ℝ) {W T : ℝ} (hW : 0<W) (hT : 0≤T)
    (M : EuclideanSpace ℝ (Fin (n+1) × K[k])→ℝ≥0∞) (hM : Measurable M) :
    let E := insert (Fin.last n) D
    let I := crossoverPositiveRegularEdges E
    let A := crossoverPositiveDefectPrecision k q c E
    let F := ginibreAdjacentSumOn I (finRotate (n+1))
      (crossoverPositivePairCoordinateRemainder (k := k) q ∘ ginibreEuclideanClip ε)
    let Q := crossoverSourcePositiveDefectClippedQuartic ε
    let H (x : Fin (n+1) × K[k]→ℝ) := ∑ i ∈ Eᶜ, ∑ p, crossoverPositiveDefectHaarCharacter k p*x (i,p)
    let mask (x : Fin (n+1) × K[k]→ℝ) :=
      toLp 2 (crossoverPositiveDefectZeroExtend E (fun i p ↦ x (i.val,p)))
    (ENNReal.ofReal (Real.sqrt (Real.pi/W)))^(E.card * Fintype.card K[k]) *
      ((ginibreFrobeniusCoordinateVolumeFactor (k+1))^Fintype.card G[n,D] *
        ∫⁻ y, crossoverSourcePositiveDefectRetainedShiftWeight (k := k) D q c ε W T y *
          M (toLp 2 (crossoverPositiveDefectZeroExtend E
            (fun i ↦ ginibreHermitianTangentComponent (y i))))) ≤
      ∫⁻ x : Fin (n+1) × K[k]→ℝ,
        ENNReal.ofReal (Real.exp (-W*(x ⬝ᵥ A *ᵥ x)+H x-W*F (toLp 2 x)+T*W*Q (toLp 2 x)))*M (mask x) := by
  intro E I A F Q H mask
  let g (z : EuclideanSpace ℝ (Fin (n+1) × K[k])) := ENNReal.ofReal (Real.exp (T*W*Q z))*M z
  have hg : Measurable g := ((((continuous_crossoverSourcePositiveDefectClippedQuartic ε).measurable.const_mul _).exp).ennreal_ofReal).mul hM
  have h := lintegral_crossoverPositiveDefectRetainedWeight_completed_with_mark k n D q c ε hW g hg
  dsimp only at h
  unfold crossoverSourcePositiveDefectRetainedShiftWeight
  simp_rw [mul_assoc (crossoverPositiveDefectRetainedWeight (k:=k) D q c ε W _)]
  change (ENNReal.ofReal (Real.sqrt (Real.pi/W)))^(E.card * Fintype.card K[k]) *
    ((ginibreFrobeniusCoordinateVolumeFactor (k+1))^Fintype.card G[n,D] *
      ∫⁻ y, crossoverPositiveDefectRetainedWeight (k := k) D q c ε W y *
        g (toLp 2 (crossoverPositiveDefectZeroExtend E (fun i ↦ ginibreHermitianTangentComponent (y i))))) ≤ _
  rw [h]
  apply lintegral_mono
  intro x
  unfold g
  change ENNReal.ofReal (Real.exp (-W*(x ⬝ᵥ A *ᵥ x)+H x-W*F (toLp 2 x)))*
    (ENNReal.ofReal (Real.exp (T*W*Q (mask x)))*M (mask x)) ≤
    ENNReal.ofReal (Real.exp (-W*(x ⬝ᵥ A *ᵥ x)+H x-W*F (toLp 2 x)+T*W*Q (toLp 2 x)))*M (mask x)
  rw [← mul_assoc]
  apply mul_le_mul' _ le_rfl
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  have hScale := mul_le_mul_of_nonneg_left (crossoverSourcePositiveDefectClippedQuartic_mask_le E ε x)
    (mul_nonneg hT hW.le)
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (add_le_add le_rfl hScale))

end NHBandPoisson
