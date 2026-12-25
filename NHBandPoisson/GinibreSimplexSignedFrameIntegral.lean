module

public import NHBandPoisson.GinibreSimplexFrameReadout
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The weighted Haar frame measure and the normalized simplex measure
agree up to the exact Wishart constants for signed tests as well. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

variable {k l m : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "R" => F⊕Fin m
local notation "M" => Matrix F F ℂ
local notation "X" => HermitianMatrixCoordinates k

def ginibreSchurSimplexField (y : Fin l→X) : J→M :=
  fun i ↦ hermitianMatrixOfCoordinates
    (ginibreConeSumSlice (hermitianMatrixReadout (1:M)) y i)

def ginibreSchurSimplexDensity (W : ℕ) (y : Fin l→X) : ℝ≥0∞ :=
  ginibreConeTupleDensity (schurFlagConeActionWeight W)
    (ginibreConeSumSlice (hermitianMatrixReadout (1:M)) y)

theorem measurable_ginibreSchurSimplexField :
    Measurable (ginibreSchurSimplexField (k:=k) (l:=l)) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (continuous_hermitianMatrixOfCoordinates k).measurable.comp
    ((measurable_pi_apply i).comp
      (measurable_ginibreConeSumSlice.comp (measurable_const.prodMk measurable_id)))

theorem measurable_ginibreSchurSimplexDensity (W : ℕ) :
    Measurable (ginibreSchurSimplexDensity (k:=k) (l:=l) W) :=
  (measurable_ginibreConeTupleDensity (measurable_schurFlagConeActionWeight W)).comp
    (measurable_ginibreConeSumSlice.comp (measurable_const.prodMk measurable_id))

theorem ginibreSchurSimplexDensity_ne_top (W : ℕ) (y : Fin l→X) :
    ginibreSchurSimplexDensity W y≠⊤ := by
  unfold ginibreSchurSimplexDensity ginibreConeTupleDensity schurFlagConeActionWeight
  apply ENNReal.mul_ne_top _ ENNReal.ofReal_ne_top
  apply ENNReal.prod_ne_top
  intro i _
  unfold hermitianConeWeight
  dsimp only
  split_ifs
  · exact ENNReal.ofReal_ne_top
  · exact ENNReal.zero_ne_top

set_option maxHeartbeats 3000000 in
theorem map_schurFlagHaarCovarianceReciprocal_eq_simplex
    (p : ℕ) (d : R≃Site (k+p) (l+1)) (hL : 3≤l+1) :
    let W := k+p
    let N := W*(l+1)
    let C := (complexWishartDensityConstant k p)^(l+1)*
      (complexWishartDensityConstant k (N-k))⁻¹
    let B (u : ComplexUnitary R) := fun i ↦ schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i
    ((complexUnitaryHaar R).withDensity (schurFlagHaarCovarianceReciprocal d)).map B=
      C • ((volume : Measure (Fin l→X)).withDensity
        (ginibreSchurSimplexDensity W)).map ginibreSchurSimplexField := by
  intro W N C B
  have hB : Measurable B := (measurable_schurFlagRingBlockMass_field d).comp
    (continuous_subtype_val.matrix_submatrix id Sum.inl).measurable
  have hS : Measurable (ginibreSchurSimplexField (k:=k) (l:=l)) := measurable_ginibreSchurSimplexField
  let f := schurFlagHaarCovarianceReciprocal d
  let d₀ := ginibreSchurSimplexDensity (k:=k) (l:=l) W
  apply Measure.ext
  intro A hA
  have h₁ : MeasurableSet (B⁻¹' A) := hB hA
  have h₂ : MeasurableSet (ginibreSchurSimplexField (k:=k) (l:=l)⁻¹' A) := hS hA
  let g : (J→M)→ℝ≥0∞ := A.indicator (fun _ ↦ 1)
  have hg : Measurable g := measurable_const.indicator hA
  rw [Measure.map_apply hB hA,withDensity_apply _ h₁,Measure.smul_apply,
    Measure.map_apply hS hA,withDensity_apply _ h₂,smul_eq_mul]
  have hMain := lintegral_schurFlagHaarCovarianceReciprocal_eq_simplex_for_gram_test p d hL g hg
  dsimp only at hMain
  convert hMain using 1
  · rw [← lintegral_indicator h₁]
    apply lintegral_congr
    intro u
    change (B⁻¹' A).indicator f u=f u*g (B u)
    by_cases hu : B u∈A <;> simp [g,hu]
  · congr 1
    rw [← lintegral_indicator h₂]
    unfold ginibreConeSimplexPartition
    apply lintegral_congr
    intro y
    unfold ginibreConeTupleDensity
    change (ginibreSchurSimplexField ⁻¹' A).indicator d₀ y=
      _*(schurFlagConeActionWeight W (ginibreSchurSimplexField y)*g (ginibreSchurSimplexField y))
    by_cases hy : ginibreSchurSimplexField y∈A
    · rw [indicator_of_mem (show y∈ginibreSchurSimplexField ⁻¹' A from hy)]
      simp only [g,indicator_of_mem hy,mul_one]
      rfl
    · rw [indicator_of_notMem (show y∉ginibreSchurSimplexField ⁻¹' A from hy)]
      simp [g,hy]

theorem integral_schurFlagHaarCovarianceReciprocal_eq_simplex_for_complex_gram_test
    (p : ℕ) (d : R≃Site (k+p) (l+1)) (hL : 3≤l+1)
    (g : (J→M)→ℂ) (hg : Measurable g) :
    let W := k+p
    let N := W*(l+1)
    let C := (complexWishartDensityConstant k p)^(l+1)*
      (complexWishartDensityConstant k (N-k))⁻¹
    (∫ u,(schurFlagHaarCovarianceReciprocal d u).toReal •
        g (fun i ↦ schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i)
          ∂complexUnitaryHaar R) =
      C.toReal • ∫ y : Fin l→X,(ginibreSchurSimplexDensity W y).toReal •
        g (ginibreSchurSimplexField y) := by
  intro W N C
  let B (u : ComplexUnitary R) := fun i ↦ schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i
  let μ := (complexUnitaryHaar R).withDensity (schurFlagHaarCovarianceReciprocal d)
  let ν := (volume : Measure (Fin l→X)).withDensity (ginibreSchurSimplexDensity W)
  have hB : Measurable B := (measurable_schurFlagRingBlockMass_field d).comp
    (continuous_subtype_val.matrix_submatrix id Sum.inl).measurable
  have hμ : ∀ᵐ u ∂complexUnitaryHaar R,schurFlagHaarCovarianceReciprocal d u<⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hν : ∀ᵐ y : Fin l→X ∂volume,ginibreSchurSimplexDensity W y<⊤ :=
    ae_of_all _ fun y ↦ (ginibreSchurSimplexDensity_ne_top W y).lt_top
  calc
    _ = ∫ u,g (B u) ∂μ :=
      (integral_withDensity_eq_integral_toReal_smul
        (measurable_schurFlagHaarCovarianceReciprocal d) hμ _).symm
    _ = ∫ A,g A ∂μ.map B := (integral_map hB.aemeasurable hg.aestronglyMeasurable).symm
    _ = C.toReal • ∫ A,g A ∂ν.map ginibreSchurSimplexField := by
      rw [map_schurFlagHaarCovarianceReciprocal_eq_simplex p d hL,integral_smul_measure]
    _ = _ := by
      rw [integral_map measurable_ginibreSchurSimplexField.aemeasurable hg.aestronglyMeasurable]
      exact congrArg (C.toReal • ·) (integral_withDensity_eq_integral_toReal_smul
        (measurable_ginibreSchurSimplexDensity W) hν _)

end NHBandPoisson
