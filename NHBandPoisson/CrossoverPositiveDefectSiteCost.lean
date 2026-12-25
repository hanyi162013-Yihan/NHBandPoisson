module

public import NHBandPoisson.CrossoverPositivePairCoercivity
public import NHBandPoisson.GinibreFrameGramLastRow

/-! The scalar beta action of one triangular increment. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

def crossoverPositiveDefectSiteCost {k : ℕ} (x : HermitianMatrixCoordinates (k+1)) : ℝ :=
  frameMassPairJensenGap (crossoverFrameLeftGram x)

theorem crossoverPositiveDefectSiteCost_nonneg {k : ℕ} (x : HermitianMatrixCoordinates (k+1)) :
    0 ≤ crossoverPositiveDefectSiteCost x := by
  refine le_trans ?_ (frameMassPairJensenGap_lower (crossoverFrameLeftGram x) (posDef_crossoverFrameLeftGram x))
  exact mul_nonneg schurScalarCoercivityConstant_pos.le
    (Finset.sum_nonneg fun _ _ ↦ le_min (sq_nonneg _) (abs_nonneg _))

theorem measurable_crossoverPositiveDefectSiteCost (k : ℕ) :
    Measurable (crossoverPositiveDefectSiteCost (k := k)) := by
  let X := HermitianMatrixCoordinates (k+1)
  let M := Matrix (Fin (k+1)) (Fin (k+1)) ℂ
  let A := crossoverFrameLeftGram (k := k)
  have hT : Continuous (ginibreFrameTriangular (k := k+1)) := continuous_ginibreFrameTriangular_allRanks
  have hA : Continuous A := hT.matrix_mul hT.matrix_conjTranspose
  have hBase : Continuous (fun x : X ↦ (1:M)+(2:ℂ) • A x) :=
    (continuous_const : Continuous (fun _ : X ↦ (1:M))).add (hA.const_smul (2:ℂ))
  have hB : Continuous (fun x : X ↦ (1/3:ℂ) • ((1:M)+(2:ℂ) • A x)) :=
    hBase.const_smul (1/3:ℂ)
  have h₁ := Real.measurable_log.comp (Complex.continuous_re.comp hA.matrix_det).measurable
  have h₂ := Real.measurable_log.comp (Complex.continuous_re.comp hB.matrix_det).measurable
  exact h₂.sub (h₁.const_mul _)

end NHBandPoisson
