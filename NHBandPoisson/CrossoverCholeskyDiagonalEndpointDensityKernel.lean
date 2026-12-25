module

public import NHBandPoisson.CrossoverCholeskyEndpointKernels
public import Mathlib.Probability.Kernel.WithDensity

/-! The log diagonal has a Gaussian endpoint density and an
independent bridge. At zero the density is the Weyl-drift
Gaussian return factor times the same zero-to-zero bridge law. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal NNReal

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

def crossoverCholeskyDiagonalEndpointDensityKernel (T v : ℝ) : Kernel ℝ P :=
  (crossoverCholeskyDiagonalPinnedKernel T).withDensity (fun y _ ↦ gaussianPDF (T*v) (T/4).toNNReal y)

instance crossoverCholeskyDiagonalEndpointDensityKernel_isSFiniteKernel (T v : ℝ) :
    IsSFiniteKernel (crossoverCholeskyDiagonalEndpointDensityKernel T v) :=
  Kernel.IsSFiniteKernel.withDensity _ fun _ _ ↦ ENNReal.ofReal_ne_top

theorem crossoverCholeskyDiagonalEndpointDensityKernel_apply (T v y : ℝ) :
    crossoverCholeskyDiagonalEndpointDensityKernel T v y=
      gaussianPDF (T*v) (T/4).toNNReal y • crossoverCholeskyDiagonalPinnedKernel T y := by
  have h : Measurable (fun p : ℝ×P ↦ gaussianPDF (T*v) (T/4).toNNReal p.1) :=
    (measurable_gaussianPDF (T*v) (T/4).toNNReal).comp measurable_fst
  unfold crossoverCholeskyDiagonalEndpointDensityKernel
  rw [Kernel.withDensity_apply _ h,withDensity_const]

theorem crossoverCholeskyDiagonalEndpointDensityKernel_zero (T v : ℝ) :
    crossoverCholeskyDiagonalEndpointDensityKernel T v 0=
      gaussianPDF (T*v) (T/4).toNNReal 0 • (crossoverCholeskyDiagonalBridgeLaw T:Measure P) := by
  rw [crossoverCholeskyDiagonalEndpointDensityKernel_apply,crossoverCholeskyDiagonalPinnedKernel_apply]
  simp only [zero_smul,add_zero,Measure.map_id']

theorem crossoverCholeskyDiagonalFreePathLaw_eq_endpointDensityKernel {T : ℝ} (hT : 0<T) (v : ℝ) :
    (crossoverCholeskyDiagonalFreePathLaw T v:Measure P)=
      crossoverCholeskyDiagonalEndpointDensityKernel T v ∘ₘ (volume:Measure ℝ) := by
  let B := crossoverCholeskyDiagonalPinnedKernel T
  let K := crossoverCholeskyDiagonalEndpointDensityKernel T v
  let d := gaussianPDF (T*v) (T/4).toNNReal
  have hVar : (T/4).toNNReal≠0 := by positivity
  have h : (crossoverCholeskyDiagonalEndpointLaw T v:Measure ℝ)=volume.withDensity d :=
    gaussianReal_of_var_ne_zero _ hVar
  rw [crossoverFreeCholeskyDiagonal_eq_pinnedKernel hT.le v,h]
  ext s hs
  change ((volume.withDensity d).bind B) s=((volume:Measure ℝ).bind K) s
  rw [Measure.bind_apply hs B.measurable.aemeasurable,Measure.bind_apply hs K.measurable.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul (volume:Measure ℝ) (measurable_gaussianPDF _ _) (B.measurable_coe hs)]
  apply lintegral_congr
  intro y
  rw [crossoverCholeskyDiagonalEndpointDensityKernel_apply,Measure.smul_apply,smul_eq_mul]
  rfl

end NHBandPoisson
