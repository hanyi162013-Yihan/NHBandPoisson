module

public import NHBandPoisson.CrossoverActualShearReturnBound
public import NHBandPoisson.GinibreFrameNormalizedRankIntegral

/-! Exponential moments of the preceding diagonal path control the
second moment of the actual finite return-density factor. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ComplexOrder Kronecker ComplexConjugate

namespace NHBandPoisson

local notation "F[" k "," l "]" => GinibreTangentFrozenComponent k→RingIncrements (l+1)

set_option maxHeartbeats 2900000 in
theorem measurable_ginibreActualFrozenShear_returnRatio {k l : ℕ} (q W : ℝ) :
    Measurable (fun f : F[k,l] ↦ ginibreRowConstraintDensityRatio
      (ginibreCyclicComplexRowCovariance l q W) (ginibreTangentFrozenClosingWeight f)) := by
  let I := Fin k
  let J := Fin (l+1)
  let M := Matrix I I ℂ
  let K := ginibreCyclicComplexRowCovariance l q W
  let S : Matrix (J×I) (J×I) ℂ := K ⊗ₖ (1:M)
  let A : (J→M)→Matrix I (J×I) ℂ := ginibreRowConstraintMatrix
  have hA : Continuous A := by
    apply continuous_matrix
    intro i p
    change Continuous (fun E : J→M ↦ conj (E p.1 p.2 i))
    exact Complex.continuous_conj.comp ((continuous_apply i).comp
      ((continuous_apply p.2).comp (continuous_apply p.1)))
  have hQ : Continuous (fun E : J→M ↦ gaussianConstraintCovariance S (A E)) :=
    (hA.matrix_mul (continuous_const (y:=S))).matrix_mul hA.matrix_conjTranspose
  let : OpensMeasurableSpace (J→M) := by
    change OpensMeasurableSpace (Fin (l+1)→Fin k→Fin k→ℂ)
    infer_instance
  have hRatio : Measurable (ginibreRowConstraintDensityRatio K (I:=I)) := by
    unfold ginibreRowConstraintDensityRatio
    exact measurable_const.div (Complex.measurable_re.comp hQ.matrix_det.measurable)
  exact hRatio.comp measurable_ginibreTangentFrozenClosingWeight

set_option maxHeartbeats 3600000 in
theorem integrable_square_ginibreActualFrozenShear_returnRatio {k l : ℕ}
    (μ : Measure F[k,l]) {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ)
    (hBulk : q≤1-δ) (hW : 0<W) :
    let P (f : F[k,l]) := (crossoverPositiveShearFrozenPaths k l f).1
    let R (f : F[k,l]) := ginibreRowConstraintDensityRatio
      (ginibreCyclicComplexRowCovariance l q W) (ginibreTangentFrozenClosingWeight f)
    let E (f : F[k,l]) := Real.exp (4*(k:ℝ)*‖P f‖)
    let b := (2/min (2/3:ℝ) (2*δ))^k
    Integrable E μ → Integrable (fun f ↦ (R f)^2) μ ∧
      (∫ f,(R f)^2 ∂μ)≤b^2*(∫ f,E f ∂μ) := by
  intro P R E b hE
  let K := ginibreCyclicComplexRowCovariance l q W
  have hK : K.PosDef := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW l).1
  have hR : Measurable R := measurable_ginibreActualFrozenShear_returnRatio q W
  have hle (f : F[k,l]) : (R f)^2≤b^2*E f := by
    have h₀ : 0≤R f := ginibreRowConstraintDensityRatio_nonneg_frozen K hK
      (fun i : Fin l ↦ ginibreTangentFrozenDiagonal f i.castSucc)
      (ginibreFrameSuccessiveClosure l k
        (ginibreFrameTangentFreeCoordinates (ginibreTangentFrozenLeadingComponents f))).1
    calc
      (R f)^2 ≤ (b*Real.exp (2*(k:ℝ)*‖P f‖))^2 :=
        pow_le_pow_left₀ h₀ (ginibreActualFrozenShear_returnRatio_le_logPath f hq hδ hBulk hW) 2
      _ = _ := by
        rw [mul_pow,← Real.exp_nat_mul]
        congr 2
        push_cast
        ring
  have hMajor : Integrable (fun f ↦ b^2*E f) μ := hE.const_mul _
  have hI : Integrable (fun f ↦ (R f)^2) μ := hMajor.mono'
    (hR.pow_const 2).aestronglyMeasurable (ae_of_all _ fun f ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hle f)
  refine ⟨hI,?_⟩
  rw [← integral_const_mul]
  exact integral_mono hI hMajor hle

end NHBandPoisson
