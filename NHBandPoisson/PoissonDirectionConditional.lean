module

public import NHBandPoisson.PoissonDirectionConditionalRing

/-! The conditional second moment (6.6) for each graph. The ring
statements use the actual neighboring rows modulo the length. The path
statements include the two endpoint blocks. All bounds use the same
constant and hold for every spectral parameter. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ProbabilityTheory Matrix

namespace NHBandPoisson

variable {W n : ℕ} {I : Type*} [Fintype I]

/-- Equation (6.6) for an exterior-measurable test on an open path. -/
theorem direction_conditional_open_nonneg (hW : 0<W) (i : Site W n) (a : Fin n)
    (w : ℂ) {c : ℝ} (hc : 0<c) (hc' : c≤1)
    {A : BandMatrix W n → Matrix I (RevisedCoreIndex W a) ℂ}
    (hA : Measurable[directionExteriorRows W a] A) :
    let μ := openMatrixLaw W n
    ∀ᵐ X ∂μ, μ⁻[fun Y ↦ ENNReal.ofReal
      (directionClippedSquare w c (A Y) (revisedCoreOpenWindow i a w Y)) |
        directionExteriorRows W a] X ≤
        ENNReal.ofReal ((48/c^2) * matrixSquareMass (A X) / W) :=
  direction_conditional_nonneg hW a (directionRefresh_openMatrixLaw a)
    (measurable_directionColumn (Function.Embedding.refl _) i a w)
    (directionLine_open hW i a w) hc hc' hA

/-- Equation (6.6) for a deterministic test on an open path. -/
theorem direction_conditional_open (hW : 0<W) (i : Site W n) (a : Fin n)
    (w : ℂ) {c : ℝ} (hc : 0<c) (hc' : c≤1)
    (A : Matrix I (RevisedCoreIndex W a) ℂ) :
    let μ := openMatrixLaw W n
    let F X := directionClippedSquare w c A (revisedCoreOpenWindow i a w X)
    Integrable F μ ∧ ∀ᵐ X ∂μ, μ[F | directionExteriorRows W a] X ≤
      (48/c^2) * matrixSquareMass A / W :=
  direction_conditional_real hW a (directionRefresh_openMatrixLaw a)
    (measurable_directionColumn (Function.Embedding.refl _) i a w)
    (directionLine_open hW i a w) hc hc' A

/-- Equation (6.6) for an exterior-measurable test on the ring. -/
theorem direction_conditional_ring_nonneg (hW : 0<W) (hn : 3≤n) (i : Site W n) (a : Fin n)
    (w : ℂ) {c : ℝ} (hc : 0<c) (hc' : c≤1)
    {A : BandMatrix W n → Matrix I (DirectionRingIndex W a) ℂ}
    (hA : Measurable[directionExteriorRows W a] A) :
    let μ := matrixLaw W n
    ∀ᵐ X ∂μ, μ⁻[fun Y ↦ ENNReal.ofReal
      (directionRingClippedSquare w c (A Y) (revisedCoreColumn Y w i)) |
        directionExteriorRows W a] X ≤
        ENNReal.ofReal ((48/c^2) * matrixSquareMass (A X) / W) := by
  obtain ⟨B,b,k,hb,rfl,rfl⟩ := exists_directionRingArc hn a i
  have hm : Measurable[directionExteriorRows W (B.block b)]
      (fun X ↦ B.directionTest hb (A X)) := by
    have m : Measurable (B.directionTest (W:=W) (I:=I) hb) := by
      apply Measurable.of_eval_matrix
      intro j l
      exact measurable_id.eval_matrix (i:=j) (j:=B.directionEquiv W hb l)
    exact m.comp hA
  have h := direction_conditional_nonneg hW (B.block b) (directionRefresh_matrixLaw _)
    (measurable_directionColumn (B.site W) k b w) (B.directionLine hW k hb w) hc hc' hm
  simpa only [directionColumn,B.directionTest_clipped hW hn hb,B.directionTest_mass] using h

/-- Equation (6.6) for a deterministic test on the ring. -/
theorem direction_conditional_ring (hW : 0<W) (hn : 3≤n) (i : Site W n) (a : Fin n)
    (w : ℂ) {c : ℝ} (hc : 0<c) (hc' : c≤1)
    (A : Matrix I (DirectionRingIndex W a) ℂ) :
    let μ := matrixLaw W n
    let F X := directionRingClippedSquare w c A (revisedCoreColumn X w i)
    Integrable F μ ∧ ∀ᵐ X ∂μ, μ[F | directionExteriorRows W a] X ≤
      (48/c^2) * matrixSquareMass A / W := by
  obtain ⟨B,b,k,hb,rfl,rfl⟩ := exists_directionRingArc hn a i
  have h := direction_conditional_real hW (B.block b) (directionRefresh_matrixLaw _)
    (measurable_directionColumn (B.site W) k b w) (B.directionLine hW k hb w) hc hc'
    (B.directionTest hb A)
  simpa only [directionColumn,B.directionTest_clipped hW hn hb,B.directionTest_mass] using h

end NHBandPoisson
