module

public import NHBandPoisson.GinibreRankOneUnitaryHeat
public import NHBandPoisson.GinibreKernelPeak
public import NHBandPoisson.GinibreNormalizedBridge

/-! The wrapped Gaussian supplies a normalized heat bridge on the actual
rank-one unitary group with its Haar probability measure. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

local notation "U" => ComplexUnitary (Fin 1)
local notation "A" => AddCircle (2*Real.pi)
local notation "μ" => complexUnitaryHaar (Fin 1)

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def ginibreRankOneHeat (t : ℝ) : U → ℝ≥0∞ :=
  ginibreRankOneUnitaryHeatKernel (Real.toNNReal t)

theorem ginibreKernelConvolutionSemigroup_rankOneHeat :
    ginibreKernelConvolutionSemigroup μ ginibreRankOneHeat := by
  intro s t hs ht u
  unfold ginibreRankOneHeat
  rw [Real.toNNReal_add hs.le ht.le]
  exact lintegral_ginibreRankOneUnitaryHeatKernel_convolution _ _
    (Real.toNNReal_pos.mpr hs) (Real.toNNReal_pos.mpr ht) u

theorem ginibreRankOneHeat_peak_at_identity {t : ℝ} (ht : 0 < t) (u : U) :
    ginibreRankOneHeat t u ≤ ginibreRankOneHeat t 1 := by
  have : MeasureTheory.Measure.IsInvInvariant μ :=
    ⟨measurePreserving_inv_complexUnitaryHaar.map_eq⟩
  exact ginibreKernelConvolutionSemigroup_peak_at_identity μ ginibreRankOneHeat
    ginibreKernelConvolutionSemigroup_rankOneHeat ht (measurable_ginibreRankOneUnitaryHeatKernel _)
      (ginibreRankOneUnitaryHeatKernel_inv _) (ginibreRankOneUnitaryHeatKernel_ne_top _
        (Real.toNNReal_pos.mpr (half_pos ht))) u

theorem isProbabilityMeasure_ginibreRankOneHeatBridge {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    IsProbabilityMeasure (ginibreNormalizedClosedBridge μ ginibreRankOneHeat τ n) := by
  have h : 0 < (Real.toNNReal ((n+1:ℝ)*τ)) := Real.toNNReal_pos.mpr (by positivity)
  exact isProbabilityMeasure_ginibreNormalizedClosedBridge μ ginibreRankOneHeat
    (fun _ ↦ measurable_ginibreRankOneUnitaryHeatKernel _) ginibreKernelConvolutionSemigroup_rankOneHeat
      hτ n (ginibreRankOneUnitaryHeatKernel_pos _ h _).ne' (ginibreRankOneUnitaryHeatKernel_ne_top _ h _)

theorem ginibreRankOneHeat_at_angle_local {x : ℝ} (hx : |x| ≤ Real.pi/2)
    (t : ℝ≥0) (ht : 0 < t) (htSmall : (t:ℝ) ≤ (2*Real.pi)^2/8) :
    let g := ENNReal.ofReal (2*Real.pi)*gaussianPDF 0 t x
    g ≤ ginibreRankOneUnitaryHeatKernel t (ginibreRankOneUnitaryAngle (x:A)) ∧
      ginibreRankOneUnitaryHeatKernel t (ginibreRankOneUnitaryAngle (x:A)) ≤
        g*ENNReal.ofReal (Real.exp (16*(t:ℝ)/(2*Real.pi)^2)) := by
  simpa only [ginibreRankOneUnitaryHeatKernel,ginibreRankOneUnitaryAngle.symm_apply_apply] using
    ginibreCircleHeatKernel_local_exp_bounds (T:=2*Real.pi) (show |x| ≤ (2*Real.pi)/4 by linarith) t ht htSmall

end NHBandPoisson
