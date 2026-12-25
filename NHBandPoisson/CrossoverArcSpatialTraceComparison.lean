module

public import NHBandPoisson.CrossoverArcRestrictionSpatialMoments
public import NHBandPoisson.CrossoverArcSpatialBorderSquare
public import NHBandPoisson.CrossoverArcRestrictionTraceComparison

/-! The finite restriction comparison follows from bounds on explicit
positive spatial Schur determinant moments. -/

@[expose] public noncomputable section

open MeasureTheory Metric
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {l k m n : ℕ}
local notation "I" => Site (1+k) (l+1)
local notation "R" => Fin 1 ⊕ Fin m
local notation "Frame" => ComplexUnitary R

def crossoverArcSpatialBorderMomentEnvelope
    (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1) (ε : ℂ)
    (δ f g : ℂ→I→ℂ) (ψ : ℂ→ℝ≥0∞) : ℝ≥0∞ :=
  let d := schurFlagRingLayout h hm
  let S := schurFlagReindexedRingSupport d
  let q := schurFlagRingPivots d (by omega : 1≤1+k)
  let γ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
  let b (a : ℂ) (i : R) := a-δ (a/ε) (d i)
  let V (a : ℂ) (u : Frame) (v : ℂ→I→ℂ) :=
    crossoverArcSpatialBorderSquaredMoment d q γ (b a) (b a) u
      (fun i ↦ v (a/ε) (d i)*u.val i (Sum.inl 0))
  ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1)*
    ∫⁻ a : ℂ,∫⁻ u : Frame,crossoverArcSchurSpatialPinDensity d q γ (b a) u*
      (ψ (a/ε)*(V a u f^(1/2:ℝ)*V a u g^(1/2:ℝ))) ∂complexUnitaryHaar R

theorem crossoverArcSpatialBorderProductIntegral_le_envelope
    (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1) (ε : ℂ)
    (δ f g : ℂ→I→ℂ) (ψ : ℂ→ℝ≥0∞) :
    crossoverArcSpatialBorderProductIntegral h hm ε δ f g ψ≤
      crossoverArcSpatialBorderMomentEnvelope h hm ε δ f g ψ := by
  unfold crossoverArcSpatialBorderProductIntegral crossoverArcSpatialBorderMomentEnvelope
  refine mul_le_mul' le_rfl (lintegral_mono fun a ↦ lintegral_mono fun u ↦ mul_le_mul' le_rfl ?_)
  exact lintegral_crossoverArcSpatialBorder_norm_product_le _ _ _ _ _ _ _ _ _

theorem exists_crossoverArcRestrictionTrace_expectedComparison_of_spatialBorders :
    ∃ C≥(0:ℝ), ∀ {l k m n : ℕ} (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1)
      (U V : Finset (Site (1+k) (l+1))) (_hVU : V⊆U)
      (H η : Site (1+k) (l+1)→ℂ) (_hη : ∀ i∉V,η i=0)
      {ε : ℂ} (_hε : ε≠0) (σ : ℂ) {J A B E : ℝ}
      (_hJ : 2≤J) (_hA : 0≤A) (_hB : 0≤B) (_hE : 0≤E)
      {f : ℂ→ℂ} (_hf : ContDiff ℝ 1 f) (_hfc : HasCompactSupport f),
      let δ (s : ℂ) := crossoverArcOrdinaryPinOffset U V H η ε s σ
      let G (s : ℂ) := crossoverArcRestrictionWeight U V s
      let v (z : ℂ) (i : Site (1+k) (l+1)) := (H i-z)*crossoverArcRestrictionWeightSlope U V i
      (∀ s∈ball (0:ℂ) (2*J),crossoverArcSpatialBorderMomentEnvelope h hm ε (δ s)
        (fun _ ↦ η) v (fun z ↦ ENNReal.ofReal ‖crossoverWirtingerBar f z‖)≤ENNReal.ofReal A) →
      (∀ s∈ball (0:ℂ) (2*J),crossoverArcSpatialBorderMomentEnvelope h hm ε (δ s)
        (fun _ ↦ η) (fun _ ↦ G s) (fun z ↦ ENNReal.ofReal ‖f z‖)≤ENNReal.ofReal (B*(1+‖s‖*E))) →
      (∫⁻ X,ENNReal.ofReal (Real.pi*‖crossoverArcRestrictionTrace U V X H η ε σ f 1-
        crossoverArcRestrictionTrace U V X H η ε σ f 0‖) ∂matrixLaw (1+k) (l+1))≤
        ENNReal.ofReal (A*(14*Real.pi+4*Real.pi*Real.log J) +
          C*B*(1/J+2*E)*(4*Real.pi*Real.log 2)) := by
  obtain ⟨C,hC,hCmp⟩ := exists_crossoverArcRestrictionTrace_expectedComparison
  refine ⟨C,hC,?_⟩
  intro l k m n h hm U V hVU H η hη ε hε σ J A B E hJ hA hB hE f hf hfc δ G v hV hT
  have hW : 0<1+k := by omega
  apply hCmp hW U V hVU H η hη hε σ hJ hA hB hE hf hfc
  · intro s hs
    have ht := (lintegral_crossoverArcRestriction_moments_le_spatialBorders h hm U V hVU H η hε s σ hf).2
    exact ht.trans ((crossoverArcSpatialBorderProductIntegral_le_envelope h hm ε (δ s) (fun _ ↦ η)
      v _).trans (hV s hs))
  · intro s hs
    have ht := (lintegral_crossoverArcRestriction_moments_le_spatialBorders h hm U V hVU H η hε s σ hf).1
    exact ht.trans ((crossoverArcSpatialBorderProductIntegral_le_envelope h hm ε (δ s) (fun _ ↦ η)
      (fun _ ↦ G s) _).trans (hT s hs))

end NHBandPoisson
