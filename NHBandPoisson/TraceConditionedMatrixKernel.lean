module

public import NHBandPoisson.MatrixTraceDecomposition
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! An everywhere-defined conditional kernel for the matrix at its
prescribed normalized trace, with exact disintegration. -/

@[expose] public noncomputable section

open Function MeasureTheory ProbabilityTheory
open scoped Matrix

namespace NHBandPoisson

variable {W L : ℕ}

def traceConditionedMatrixKernel (M : Measure (BandMatrix W L)) : Kernel ℂ (BandMatrix W L) :=
  (Kernel.id ×ₖ Kernel.const ℂ M).map addScalarMatrix

instance (M : Measure (BandMatrix W L)) [IsProbabilityMeasure M] :
    IsMarkovKernel (traceConditionedMatrixKernel M) :=
  Kernel.IsMarkovKernel.map _ (continuous_addScalarMatrix W L).measurable

theorem traceConditionedMatrixKernel_apply (M : Measure (BandMatrix W L)) [IsProbabilityMeasure M] (t : ℂ) :
    traceConditionedMatrixKernel M t = M.map (fun A ↦ A+t • 1) := by
  let F := addScalarMatrix (W := W) (ℓ := L)
  let T (A : BandMatrix W L) := A+t • 1
  have hF : Measurable F := (continuous_addScalarMatrix W L).measurable
  have hT : Measurable T := (continuous_id.add continuous_const).measurable
  apply Measure.ext_of_lintegral
  intro H hH
  change (∫⁻ A,H A ∂((Kernel.id ×ₖ Kernel.const ℂ M).map F) t) = ∫⁻ A,H A ∂M.map T
  rw [Kernel.lintegral_map _ hF _ hH]
  change (∫⁻ p,(H ∘ F) p ∂(Kernel.id ×ₖ Kernel.const ℂ M) t) = _
  rw [Kernel.lintegral_id_prod (hH.comp hF),Kernel.const_apply,
    lintegral_map hH hT]
  rfl

theorem measure_map_trace_eq_compProd_of_trace_decomposition
    (μ M : Measure (BandMatrix W L)) [IsProbabilityMeasure M]
    (γ : Measure ℂ) [IsProbabilityMeasure γ]
    (hDec : μ.map (fun A ↦ (matrixMeanTrace A,traceCenteredMatrix A)) = γ.prod M) :
    μ.map (fun A ↦ (matrixMeanTrace A,A)) = γ ⊗ₘ traceConditionedMatrixKernel M := by
  let T (p : ℂ × BandMatrix W L) := (p.1,addScalarMatrix p)
  have hT : Measurable T := measurable_fst.prodMk (continuous_addScalarMatrix W L).measurable
  have hDecM : Measurable (fun A : BandMatrix W L ↦ (matrixMeanTrace A,traceCenteredMatrix A)) :=
    (continuous_matrixMeanTrace W L).measurable.prodMk (continuous_traceCenteredMatrix W L).measurable
  have hGraph : μ.map (fun A ↦ (matrixMeanTrace A,A)) = (γ.prod M).map T := by
    rw [← hDec,Measure.map_map hT hDecM]
    congr 1
    funext A
    simp [T,traceCenteredMatrix,addScalarMatrix]
  rw [hGraph]
  apply Measure.ext_of_lintegral
  intro H hH
  rw [lintegral_map hH hT]
  change (∫⁻ p,(H ∘ T) p ∂γ.prod M) = _
  rw [lintegral_prod _ (hH.comp hT).aemeasurable,Measure.lintegral_compProd hH]
  apply lintegral_congr
  intro t
  have hHₜ : Measurable (fun A : BandMatrix W L ↦ H (t,A)) := hH.comp
    (measurable_const.prodMk measurable_id)
  have hF : Measurable (fun A : BandMatrix W L ↦ A+t • (1:BandMatrix W L)) :=
    (continuous_id.add continuous_const).measurable
  rw [traceConditionedMatrixKernel_apply,lintegral_map hHₜ hF]
  rfl

theorem matrixLaw_map_trace_eq_compProd (hW : 0 < W) (hL : 0 < L) :
    (matrixLaw W L).map (fun A ↦ (matrixMeanTrace A,A)) =
      (circularGaussian (traceShiftVariance W L)) ⊗ₘ traceConditionedMatrixKernel (centeredRingLaw W L) :=
  measure_map_trace_eq_compProd_of_trace_decomposition _ _ _ (matrixLaw_map_meanTrace_traceCenteredMatrix hW hL)

theorem openMatrixLaw_map_trace_eq_compProd (hW : 0 < W) (hL : 0 < L) :
    (openMatrixLaw W L).map (fun A ↦ (matrixMeanTrace A,A)) =
      (circularGaussian (traceShiftVariance W L)) ⊗ₘ traceConditionedMatrixKernel (centeredOpenLaw W L) :=
  measure_map_trace_eq_compProd_of_trace_decomposition _ _ _ (openMatrixLaw_map_meanTrace_traceCenteredMatrix hW hL)

end NHBandPoisson

