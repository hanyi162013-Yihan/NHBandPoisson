module

public import NHBandPoisson.SchurFlagRingOrdinaryFactors
public import NHBandPoisson.GinibreWishartPolarLaw

/-! The conditional moment as a polar integral of the ordinary and special factors. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ComplexOrder ComplexConjugate NNReal ENNReal BigOperators

namespace NHBandPoisson

variable {l k n m : ℕ}
local notation "J" => Fin (l+1)
local notation "R" => Fin k ⊕ Fin m
local notation "I" => J × Fin k
local notation "P" => Fin (k*l)
local notation "F" => Fin k → ℂ
local notation "Xi" => J × (Fin k × Fin k) → ℂ
local notation "H" => Matrix (Fin k) (Fin k) ℂ × ComplexUnitary (Fin k)

private theorem continuous_ginibreDualityFlavorCovarianceMatrix_aux
    (D : Matrix (Fin m) (Fin m) ℂ) (z : F)
    (E B : J → Matrix (Fin m) (Fin m) ℂ) :
    Continuous (fun ξ : Xi ↦ ginibreDualityFlavorCovarianceMatrix D z E B ξ) := by
  apply continuous_matrix
  intro p q
  rcases p with p|p <;> rcases q with q|q
  · exact continuous_const
  · change Continuous (fun ξ : Xi ↦ -(∑ i : J, E i p.1 q.1 * ξ (i,(p.2,q.2))))
    exact (continuous_finsetSum _ (fun i _ ↦ continuous_const.mul
      (continuous_apply ((i,(p.2,q.2)) : J × (Fin k × Fin k))))).neg
  · change Continuous (fun ξ : Xi ↦ ∑ i : J, B i p.1 q.1 * conj (ξ (i,(q.2,p.2))))
    exact continuous_finsetSum _ (fun i _ ↦
      continuous_const.mul (Complex.continuous_conj.comp
        (continuous_apply ((i,(q.2,p.2)) : J × (Fin k × Fin k)))))
  · exact continuous_const

theorem continuous_schurFlagRingGinibreDualityMatrix (d : R ≃ Site (k+n) (l+1))
    (u : ComplexUnitary R) (z : F) (v : FlagLowerEntry k → ℂ) :
    Continuous (fun ξ : Xi ↦ schurFlagRingGinibreDualityMatrix d u z v ξ) :=
  continuous_ginibreDualityFlavorCovarianceMatrix_aux _ _ _ _

/-- At a full-rank flag, the finite conditional determinant moment is the integral
of the factored dual determinant under independent Wishart radii and Haar angles. -/
theorem coe_toReal_schurFlagHaarDetMoment_eq_polarOrdinaryFactors
    (d : R ≃ Site (k+n) (l+1))
    (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d))
    (hW : 0 < k+n) (u : ComplexUnitary R)
    (hMass : ∀ i, (schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef)
    (hV : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) (schurFlagUnitaryColumns u) r).det ≠ 0) :
    ∃ Q : Matrix I (Fin k) ℂ, ∃ U : Matrix I P ℂ, ∀ (z : F) (v : FlagLowerEntry k → ℂ),
      let w : ℝ≥0 := ((k+n : ℕ) : ℝ≥0)
      let ν := Measure.pi (fun _ : J ↦
        (ginibreScaledWishartLaw w k k).prod (complexUnitaryHaar (Fin k)))
      ((schurFlagHaarDetMoment (schurFlagReindexedRingSupport d) q (6*w)⁻¹ u z v).toReal : ℂ) =
        ∫ x : J → H,
          (ginibreProjectedFlagDualMatrix ginibreRingAmplitudeBlock ginibreRingAmplitudeActive
              Q U (schurFlagUpperOfSpectral z v) z (ginibrePolarFlatArray x)).det *
            ∏ i : J, (ginibreOrdinaryCoordinateMatrix z (fun j ↦ ginibreRingOrdinaryWeight j i)
              i (ginibrePolarFlatArray x)).det^n ∂ν := by
  obtain ⟨Q,U,B,hB,hFactors⟩ := det_schurFlagRingGinibreDualityMatrix_ordinarySpecial d u hMass
  refine ⟨Q,U,?_⟩
  intro z v w ν
  rw [coe_toReal_schurFlagHaarDetMoment_eq_ginibreDuality d q hW u z v hV]
  let ξ := ginibrePolarFlatArray (L := l+1) (k := k)
  have hw : 0 < w := by
    change (0:ℝ≥0) < ((k+n : ℕ) : ℝ≥0)
    exact_mod_cast hW
  have hMeasure : MeasurePreserving ξ ν
      (Measure.pi (fun _ : J × (Fin k × Fin k) ↦ circularGaussian (2*w)⁻¹)) :=
    measurePreserving_ginibrePolarFlatArray w hw
  have hContinuous := (continuous_schurFlagRingGinibreDualityMatrix d u z v).matrix_det
  change (∫ g : Xi, (schurFlagRingGinibreDualityMatrix d u z v g).det
    ∂Measure.pi (fun _ : J × (Fin k × Fin k) ↦ circularGaussian (2*w)⁻¹)) = _
  rw [← hMeasure.map_eq]
  have hMap := integral_map (μ := ν) hMeasure.measurable.aemeasurable hContinuous.measurable.aestronglyMeasurable
  rw [hMap]
  simp_rw [hFactors]
  rfl

end NHBandPoisson
