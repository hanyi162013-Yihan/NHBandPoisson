module

public import NHBandPoisson.CrossoverArcSpatialMomentComparison

/-! The first and velocity moments of the finite restriction trace
are bounded by the spatial Schur border products. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {l k m n : ℕ}
local notation "I" => Site (1+k) (l+1)
local notation "R" => Fin 1 ⊕ Fin m
local notation "U" => ComplexUnitary R

def crossoverArcSpatialBorderProductIntegral
    (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1) (ε : ℂ)
    (δ f g : ℂ→I→ℂ) (ψ : ℂ→ℝ≥0∞) : ℝ≥0∞ :=
  let d := schurFlagRingLayout h hm
  let S := schurFlagReindexedRingSupport d
  let q := schurFlagRingPivots d (by omega : 1≤1+k)
  let γ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
  let b (a : ℂ) (i : R) := a-δ (a/ε) (d i)
  let B (a : ℂ) (u : U) (v : ℂ→I→ℂ) (x : SchurFlagSplitRows S q) :=
    crossoverRankOneSpatialBorder d q (b a) (b a) u (fun i ↦ v (a/ε) (d i)*u.val i (Sum.inl 0)) x
  ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1)*
    ∫⁻ a : ℂ,∫⁻ u : U,crossoverArcSchurSpatialPinDensity d q γ (b a) u*
      ∫⁻ x,ψ (a/ε)*ENNReal.ofReal (‖B a u f x‖*‖B a u g x‖) ∂schurFlagRegressionSampleLaw S q γ
      ∂complexUnitaryHaar R

theorem crossoverArcOrdinaryPinOffset_sub (A D : Finset I) (H η : I→ℂ) (ε s σ z : ℂ) (i : I) :
    ε*z-crossoverArcOrdinaryPinOffset A D H η ε s σ z i=
      ε*((z-H i)*crossoverArcRestrictionWeight A D s i-σ*η i) := by
  unfold crossoverArcOrdinaryPinOffset
  ring

private theorem ofReal_normProduct_weight_le (L : ℝ≥0∞) (x y t : ℝ) (hx : 0≤x) (hy : 0≤y) :
    L*ENNReal.ofReal (x*y*t)≤L*(ENNReal.ofReal t*ENNReal.ofReal (x*y)) := by
  rw [ENNReal.ofReal_mul (mul_nonneg hx hy),mul_comm (ENNReal.ofReal (x*y))]

set_option maxHeartbeats 4200000 in
theorem lintegral_crossoverArcRestriction_moments_le_spatialBorders
    (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1) (A D : Finset I) (hDA : D⊆A) (H η : I→ℂ)
    {ε : ℂ} (hε : ε≠0) (s σ : ℂ) {f : ℂ→ℂ} (hf : ContDiff ℝ 1 f) :
    let δ := crossoverArcOrdinaryPinOffset A D H η ε s σ
    let G := crossoverArcRestrictionWeight A D s
    let v (z : ℂ) (i : I) := (H i-z)*crossoverArcRestrictionWeightSlope A D i
    (∫⁻ X,crossoverArcRestrictionTraceAbsoluteRootSum A D X H η ε s σ f ∂matrixLaw (1+k) (l+1))≤
      crossoverArcSpatialBorderProductIntegral h hm ε δ (fun _ ↦ η) (fun _ ↦ G)
        (fun z ↦ ENNReal.ofReal ‖f z‖) ∧
    (∫⁻ X,(∑' z : crossoverArcSimpleRoots (crossoverArcRestrictionPencilPolynomial A D X H η ε s σ),
      crossoverArcRestrictionRootVelocityMark A D X H η ε s σ f z) ∂matrixLaw (1+k) (l+1))≤
      crossoverArcSpatialBorderProductIntegral h hm ε δ (fun _ ↦ η) v
        (fun z ↦ ENNReal.ofReal ‖crossoverWirtingerBar f z‖) := by
  intro δ G v
  have hW : 0<1+k := by omega
  obtain ⟨h₁,h₂⟩ := lintegral_crossoverArcRestriction_moments_eq_ordinaryReadouts hW A D hDA H η hε s σ hf
  have hδ (i : I) : Measurable (fun z ↦ δ z i) :=
    ((continuous_apply i).comp (continuous_crossoverArcOrdinaryPinOffset A D H η ε s σ)).measurable
  have hv (i : I) : Measurable (fun z ↦ v z i) :=
    ((continuous_const.sub continuous_id).mul continuous_const).measurable
  have hg₁ := lintegral_crossoverArcOrdinaryRootSum_cofactorProduct_le_spatialBorders h hm hε δ
    (fun _ ↦ η) (fun _ ↦ G) (fun z ↦ ENNReal.ofReal ‖f z‖)
    hδ (fun _ ↦ measurable_const) (fun _ ↦ measurable_const) hf.continuous.norm.measurable.ennreal_ofReal
  have hg₂ := lintegral_crossoverArcOrdinaryRootSum_cofactorProduct_le_spatialBorders h hm hε δ
    (fun _ ↦ η) v (fun z ↦ ENNReal.ofReal ‖crossoverWirtingerBar f z‖)
    hδ (fun _ ↦ measurable_const) hv
    (crossoverWirtingerBar_continuous hf).norm.measurable.ennreal_ofReal
  constructor
  · rw [h₁]
    refine le_trans ?_ hg₁
    apply lintegral_mono
    intro X
    apply ENNReal.tsum_le_tsum
    intro z
    exact ofReal_normProduct_weight_le _ _ _ _ (norm_nonneg _) (norm_nonneg _)
  · rw [h₂]
    refine le_trans ?_ hg₂
    apply lintegral_mono
    intro X
    apply ENNReal.tsum_le_tsum
    intro z
    split_ifs
    · exact ofReal_normProduct_weight_le _ _ _ _ (norm_nonneg _) (norm_nonneg _)
    · exact zero_le

end NHBandPoisson
