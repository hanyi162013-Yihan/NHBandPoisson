module

public import NHBandPoisson.RevisedCoreShiftCompare

/-! Transfer through the exterior law with a separate cost for the
rare event in the shifted distribution. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


variable {N : ℕ} {w : ℂ} {c : ℝ}
local notation "E" => (Function.Embedding.refl (Site W n))
local notation "μ" => (openMatrixLaw W n)

/-- Information used to move from an ordinary path to an unshifted
completion, for either the block ratio or the window ratio. -/
structure RevisedCoreShiftTest (i : Site W n) (w : ℂ) (N : ℕ) (c : ℝ)
    (q : BandMatrix W n → ℝ) where
  P : BandMatrix W n → Prop
  measurable : Measurable q
  nonneg : ∀ T, 0 ≤ q T
  supported : ∀ a, (∀ᵐ X ∂μ, P (revisedCorePartialShift a w X)) ∧
    (∀ᵐ X ∂μ, P (shiftedBandMatrix X w))
  compare (a : Fin n) (T : BandMatrix W n)
    (hs : DirectionSupported E a T) (hT : T.det ≠ 0) (hpin : T⁻¹ (a,i.2) i ≠ 0)
    (h₀ : ∀ᵐ Y ∂μ, (revisedCoreChange a T 0 Y).det ≠ 0)
    (h₁ : ∀ᵐ Y ∂μ, (revisedCoreChange a T w Y).det ≠ 0)
    (hpos : ∀ᵐ Y ∂μ, P (revisedCoreChange a T w Y))
    (U : Set (BandMatrix W n))
    (hu : ∀ᵐ Y ∂μ, Y ∉ U → a = i.1 ∨
      directionEnergy w (revisedCoreInverseWindow i a (revisedCoreChange a T w Y)) ≤ 1-c) :
    (∫⁻ Y, ENNReal.ofReal (q (revisedCoreChange a T 0 Y)) ∂μ) ≤
      ENNReal.ofReal (revisedCoreTransferCost N c) *
        ∫⁻ Y, revisedCorePayment W (fun X ↦ q
          (revisedCoreChange a T w X)) U Y ∂μ

theorem revisedCore_shift_refresh {i : Site W n} {q : BandMatrix W n → ℝ}
    (test : RevisedCoreShiftTest i w N c q) (a : Fin n)
    (D₀ D₁ : BandMatrix W n → BandMatrix W n)
    (hD₀ : Measurable D₀) (hD₁ : Measurable D₁)
    (h₀ : ∀ᵐ X ∂μ, (D₀ X).det ≠ 0)
    (h₁ : ∀ᵐ X ∂μ, (D₁ X).det ≠ 0)
    (hs : ∀ᵐ X ∂μ, DirectionSupported E a (D₁ X) ∧ (D₁ X)⁻¹ (a,i.2) i ≠ 0)
    (he₀ : ∀ X Y, D₀ (directionRefresh a (X,Y)) = revisedCoreChange a (D₁ X) 0 Y)
    (he₁ : ∀ X Y, D₁ (directionRefresh a (X,Y)) = revisedCoreChange a (D₁ X) w Y)
    (hpos : ∀ᵐ Y ∂μ, test.P (D₁ Y))
    (U : Set (BandMatrix W n)) (hU : MeasurableSet U)
    (hu : ∀ X, X ∉ U → a = i.1 ∨ directionEnergy w (revisedCoreInverseWindow i a (D₁ X)) ≤ 1-c) :
    (∫⁻ Y, ENNReal.ofReal (q (D₀ Y)) ∂μ) ≤
      ENNReal.ofReal (revisedCoreTransferCost N c) * ∫⁻ Y, revisedCorePayment W
        (fun X ↦ q (D₁ X)) U Y ∂μ := by
  apply revisedCore_refresh_payment a _ test.measurable _ _ hD₀ hD₁ U hU
  have h := (directionRefresh_openMatrixLaw (W:=W) a).quasiMeasurePreserving
  filter_upwards [hs,h₁,Measure.ae_ae_of_ae_prod (h.ae h₀),
    Measure.ae_ae_of_ae_prod (h.ae h₁),Measure.ae_ae_of_ae_prod (h.ae hpos)]
      with X hs' hT hx hy hz
  simp only [he₀,he₁] at hx hy hz ⊢
  refine test.compare a _ hs'.1 hT hs'.2 hx hy hz _
    (Filter.Eventually.of_forall fun Y hY ↦ ?_)
  simpa only [he₁] using hu (directionRefresh a (X,Y)) hY

end NHBandPoisson

