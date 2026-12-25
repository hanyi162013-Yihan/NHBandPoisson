module

public import NHBandPoisson.GinibreRankOneUnitaryCircle

/-! The rank-one matrix heat kernel has pointwise convolution and
normalization against the unitary Haar probability measure. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

local notation "U" => ComplexUnitary (Fin 1)
local notation "A" => AddCircle (2*Real.pi)

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def ginibreRankOneUnitaryHeatKernel (t : ℝ≥0) (u : U) : ℝ≥0∞ :=
  ginibreCircleHeatKernel (2*Real.pi) t (ginibreRankOneUnitaryAngle.symm u)

theorem measurable_ginibreRankOneUnitaryHeatKernel (t : ℝ≥0) :
    Measurable (ginibreRankOneUnitaryHeatKernel t) :=
  (measurable_ginibreCircleHeatKernel t).comp ginibreRankOneUnitaryAngle.symm.continuous.measurable

theorem ginibreRankOneUnitaryHeatKernel_inv (t : ℝ≥0) (u : U) :
    ginibreRankOneUnitaryHeatKernel t u⁻¹=ginibreRankOneUnitaryHeatKernel t u := by
  have h : ginibreRankOneUnitaryAngle.symm u⁻¹=-(ginibreRankOneUnitaryAngle.symm u) := by
    apply ginibreRankOneUnitaryAngle.injective
    rw [ginibreRankOneUnitaryAngle_neg,ginibreRankOneUnitaryAngle.apply_symm_apply,
      ginibreRankOneUnitaryAngle.apply_symm_apply]
  unfold ginibreRankOneUnitaryHeatKernel
  rw [h,ginibreCircleHeatKernel_neg]

theorem lintegral_ginibreRankOneUnitaryHeatKernel (t : ℝ≥0) (ht : 0 < t) :
    (∫⁻ u, ginibreRankOneUnitaryHeatKernel t u ∂complexUnitaryHaar (Fin 1))=1 := by
  rw [← measurePreserving_ginibreRankOneUnitaryAngle.map_eq,
    lintegral_map (measurable_ginibreRankOneUnitaryHeatKernel t)
      ginibreRankOneUnitaryAngle.continuous.measurable]
  simp only [ginibreRankOneUnitaryHeatKernel,ginibreRankOneUnitaryAngle.symm_apply_apply]
  exact lintegral_ginibreCircleHeatKernel t ht

theorem lintegral_ginibreRankOneUnitaryHeatKernel_convolution
    (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t) (u : U) :
    (∫⁻ x, ginibreRankOneUnitaryHeatKernel s x*ginibreRankOneUnitaryHeatKernel t (x⁻¹*u)
      ∂complexUnitaryHaar (Fin 1)) = ginibreRankOneUnitaryHeatKernel (s+t) u := by
  let a := ginibreRankOneUnitaryAngle.symm u
  have hf : Measurable (fun x : U ↦ ginibreRankOneUnitaryHeatKernel s x*
      ginibreRankOneUnitaryHeatKernel t (x⁻¹*u)) :=
    (measurable_ginibreRankOneUnitaryHeatKernel s).mul
      ((measurable_ginibreRankOneUnitaryHeatKernel t).comp (measurable_inv.mul_const u))
  rw [← measurePreserving_ginibreRankOneUnitaryAngle.map_eq,
    lintegral_map hf ginibreRankOneUnitaryAngle.continuous.measurable]
  have he (x : A) : ginibreRankOneUnitaryAngle.symm ((ginibreRankOneUnitaryAngle x)⁻¹*u)=a-x := by
    apply ginibreRankOneUnitaryAngle.injective
    rw [ginibreRankOneUnitaryAngle.apply_symm_apply,sub_eq_neg_add,ginibreRankOneUnitaryAngle_add,
      ginibreRankOneUnitaryAngle_neg,show ginibreRankOneUnitaryAngle a=u from
        ginibreRankOneUnitaryAngle.apply_symm_apply _]
  simp only [ginibreRankOneUnitaryHeatKernel,ginibreRankOneUnitaryAngle.symm_apply_apply,he]
  exact lintegral_ginibreCircleHeatKernel_convolution s t hs ht a

theorem ginibreRankOneUnitaryHeatKernel_pos (t : ℝ≥0) (ht : 0 < t) (u : U) :
    0 < ginibreRankOneUnitaryHeatKernel t u := ginibreCircleHeatKernel_pos t ht _

theorem ginibreRankOneUnitaryHeatKernel_ne_top (t : ℝ≥0) (ht : 0 < t) (u : U) :
    ginibreRankOneUnitaryHeatKernel t u ≠ ∞ := ginibreCircleHeatKernel_ne_top t ht _

end NHBandPoisson
