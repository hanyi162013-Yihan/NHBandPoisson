module

public import NHBandPoisson.RevisedCoreShiftPayment
public import NHBandPoisson.RevisedCoreCenteredRatio

/-! Comparison of first moments after the shift is restored on one block.
The normalization by the source window is homogeneous of degree zero. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


variable {N : ℕ} {w : ℂ} {c : ℝ}
local notation "E" => (Function.Embedding.refl (Site W n))
local notation "μ" => (openMatrixLaw W n)

def revisedCoreTransferCost (N : ℕ) (c : ℝ) := 6 * (2*revisedCoreShiftCost N c)

theorem revisedCoreTransferCost_pos (hN : 0 < N) (hc : 0 < c) (hc' : c ≤ 1) :
    0 < revisedCoreTransferCost N c := by
  have := revisedCoreShiftCost_pos hN hc hc'
  unfold revisedCoreTransferCost
  positivity

theorem revisedCore_compare_shifted_mean {d : ℕ} {p : Fin d} {I J : Type*} [Fintype I] [Fintype J]
    {Z : BandMatrix W n → DirectionArray p} {A : Matrix I (Fin d) ℂ} {B : Matrix J (Fin d) ℂ}
    {f : BandMatrix W n → ℝ} {P : ℝ≥0∞}
    (hZ : MeasurePreserving Z μ (directionArrayLaw p)) (hB : 0 < matrixSquareMass B)
    (h₀' : ∀ᵐ Y ∂μ, f Y = Real.sqrt (directionTotal (A *ᵥ directionNull (Z Y))) /
      Real.sqrt (directionTotal (B *ᵥ directionNull (Z Y))))
    (h₁' : ENNReal.ofReal (Real.sqrt (matrixSquareMass A) / Real.sqrt (matrixSquareMass B)) ≤
      ENNReal.ofReal (2*revisedCoreShiftCost N c) * P) :
    (∫⁻ Y, ENNReal.ofReal (f Y) ∂μ) ≤ ENNReal.ofReal (revisedCoreTransferCost N c) * P := by
  let F (z : DirectionArray p) := ENNReal.ofReal (Real.sqrt (directionTotal (A *ᵥ directionNull z)) /
    Real.sqrt (directionTotal (B *ᵥ directionNull z)))
  have hm : Measurable F := by
    let G (v : Fin d → ℂ) := ENNReal.ofReal (Real.sqrt (directionTotal (A *ᵥ v)) /
      Real.sqrt (directionTotal (B *ᵥ v)))
    have hg : Measurable G := by
      unfold G directionTotal
      fun_prop
    exact hg.comp (measurable_directionNull _)
  have he : (∫⁻ Y, ENNReal.ofReal (f Y) ∂μ) = ∫⁻ z, F z ∂directionArrayLaw p := by
    rw [← hZ.lintegral_comp hm]
    exact lintegral_congr_ae (h₀'.mono fun _ h ↦ congrArg ENNReal.ofReal h)
  rw [he]
  refine (revisedCore_centered_ratio p A B hB).trans ?_
  rw [revisedCoreTransferCost,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6),mul_assoc]
  exact mul_le_mul_of_nonneg_left h₁' zero_le

set_option maxHeartbeats 750000 in
theorem revisedCore_shift_column_compare (hW : 4 ≤ W) (hw : ‖w‖^2 ≤ 1)
    (hN : 0 < N) (hp : revisedCorePrice N ≤ ENNReal.ofReal (1/16384))
    (hc : 0 < c) (hc' : c ≤ 1)
    (i : Site W n) (a k : Fin n) (T : BandMatrix W n)
    (hs : DirectionSupported E a T) (hT : T.det ≠ 0) (hpin : T⁻¹ (a,i.2) i ≠ 0)
    (h₀ : ∀ᵐ Y ∂μ, (revisedCoreChange a T 0 Y).det ≠ 0)
    (h₁ : ∀ᵐ Y ∂μ, (revisedCoreChange a T w Y).det ≠ 0)
    (hpos : ∀ᵐ Y ∂μ, 0 < ‖revisedCoreInverseWindow i i.1 (revisedCoreChange a T w Y)‖)
    (U : Set (BandMatrix W n))
    (hu : ∀ᵐ Y ∂μ, Y ∉ U → a = i.1 ∨
      directionEnergy w (revisedCoreInverseWindow i a (revisedCoreChange a T w Y)) ≤ 1-c) :
    (∫⁻ Y, ENNReal.ofReal (revisedCoreWindowQuot i k (revisedCoreChange a T 0 Y)) ∂μ) ≤
      ENNReal.ofReal (revisedCoreTransferCost N c) *
        ∫⁻ Y, revisedCorePayment W (fun X ↦ revisedCoreWindowQuot i k
          (revisedCoreChange a T w X)) U Y ∂μ := by
  obtain ⟨d,p,Z,A,B,hZ,hB,h₀',h₁'⟩ := revisedCore_shift_column_frame hW hw hN hp
    hc hc' i a k T hs hT hpin h₀ h₁ hpos U hu
  exact revisedCore_compare_shifted_mean hZ hB h₀' h₁'

end NHBandPoisson

