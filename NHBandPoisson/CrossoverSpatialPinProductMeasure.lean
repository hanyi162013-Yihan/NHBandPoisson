module

public import NHBandPoisson.CrossoverSpatialMicroscopicPinCoordinates

/-! The normalized coordinate comparison also acts on bounded marked
tests, using the same positive frame, strict, radial and angular measure. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Matrix Set
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "P[" k "]" => FlagLowerEntry (k+1)
local notation "U[" k "]" => ComplexUnitary F[k]
local notation "H[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "C[" k "," l "]" => (J[l] → H[k]) × (J[l] → U[k])
local notation "Ω[" k "," l "]" => X[k,l] × ((P[k] → ℂ) × C[k,l])

def crossoverSpatialPinProductMeasure (k l W : ℕ) : Measure Ω[k,l] :=
  (ginibreFrameNormalizedTrueTangentMeasure k l W 0).prod
    (((ENNReal.ofReal (Real.pi⁻¹))^Fintype.card P[k] • (volume : Measure (P[k] → ℂ))).prod
      (crossoverSpatialFullRadialAngularMeasure k l W))

theorem lintegral_crossoverSpatialPinProductMeasure (k l W : ℕ)
    (f : Ω[k,l] → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, f p ∂crossoverSpatialPinProductMeasure k l W) =
      ∫⁻ x, (ENNReal.ofReal (Real.pi⁻¹))^Fintype.card P[k] *
        (∫⁻ u, ∫⁻ p, f (x,u,p) ∂crossoverSpatialFullRadialAngularMeasure k l W)
          ∂ginibreFrameNormalizedTrueTangentMeasure k l W 0 := by
  let μ := ginibreFrameNormalizedTrueTangentMeasure k l W 0
  let ν := (ENNReal.ofReal (Real.pi⁻¹))^Fintype.card P[k] • (volume : Measure (P[k] → ℂ))
  let η := crossoverSpatialFullRadialAngularMeasure k l W
  have : SFinite η := crossoverSpatialFullRadialAngularMeasure_sFinite k l W
  have : SFinite ν := by dsimp only [ν]; infer_instance
  change (∫⁻ p, f p ∂μ.prod (ν.prod η)) = _
  rw [lintegral_prod _ hf.aemeasurable]
  apply lintegral_congr
  intro x
  let g (p : (P[k] → ℂ) × C[k,l]) := f (x,p)
  have hg : Measurable g := hf.comp (measurable_const.prodMk measurable_id)
  change (∫⁻ p, g p ∂ν.prod η) = _
  rw [lintegral_prod _ hg.aemeasurable]
  dsimp only [ν]
  rw [lintegral_smul_measure, smul_eq_mul]

def crossoverSpatialPinCoordinateDifference (k l W : ℕ) (ξ : F[k] → ℂ) (a : J[l] → ℂ)
    (p : Ω[k,l]) : ℂ :=
  crossoverSpatialMicroscopicPinCoordinateWeight k l W p.1 (crossoverSpatialPhysicalComplement p.1) ξ a
    p.2.1 p.2.2 -
  crossoverSpatialMicroscopicPinCoordinateWeight k l W p.1 (crossoverSpatialPhysicalComplement p.1) ξ 0
    p.2.1 p.2.2

theorem measurable_crossoverSpatialPinCoordinateDifference (k l W : ℕ) (ξ : F[k] → ℂ) (a : J[l] → ℂ) :
    Measurable (crossoverSpatialPinCoordinateDifference k l W ξ a) := by
  let read (p : Ω[k,l]) : (X[k,l] × (P[k] → ℂ)) × C[k,l] := ((p.1,p.2.1),p.2.2)
  have hRead : Measurable read := (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd)
  have h (source : J[l] → ℂ) := (measurable_crossoverSpatialMicroscopicPinCoordinateWeight k l W
    crossoverSpatialPhysicalComplement measurable_crossoverSpatialPhysicalComplement ξ source).comp hRead
  exact (h a).sub (h 0)

theorem enorm_integral_crossoverSpatialPinCoordinateDifference_test_le (k l W : ℕ)
    (ξ : F[k] → ℂ) (a : J[l] → ℂ) (g : Ω[k,l] → ℂ) {B : ℝ} (hB : 0 ≤ B) (hg : ∀ p, ‖g p‖ ≤ B) :
    ‖∫ p, g p * crossoverSpatialPinCoordinateDifference k l W ξ a p
      ∂crossoverSpatialPinProductMeasure k l W‖ₑ ≤
      ENNReal.ofReal B * ∫⁻ p, ENNReal.ofReal ‖crossoverSpatialPinCoordinateDifference k l W ξ a p‖
        ∂crossoverSpatialPinProductMeasure k l W := by
  let μ := crossoverSpatialPinProductMeasure k l W
  let d := crossoverSpatialPinCoordinateDifference k l W ξ a
  refine (enorm_integral_le_lintegral_enorm (fun p ↦ g p*d p)).trans ?_
  have h (p : Ω[k,l]) : ‖g p*d p‖ₑ ≤ ENNReal.ofReal B * ENNReal.ofReal ‖d p‖ := by
    rw [← ofReal_norm, ← ENNReal.ofReal_mul hB, norm_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hg p) (norm_nonneg _))
  exact (lintegral_mono (μ:=μ) h).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)

end NHBandPoisson
