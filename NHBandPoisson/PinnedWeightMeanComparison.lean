module

public import NHBandPoisson.PinnedWeightMean
public import NHBandPoisson.BoxIntervalPinnedWeightLocality
public import NHBandPoisson.RingPinnedDensity

/-! The absolute pinned weight bound compares the corresponding
per-row expectations for a box and its shared interval. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W ℓ r m : ℕ}

theorem abs_pinnedWeightMean_sub_le_of_coupling
    (R : Fin ℓ → Fin ℓ → Prop) (S : Fin r → Fin r → Prop) [DecidableRel R] [DecidableRel S]
    (μ : Measure (BandMatrix W ℓ)) (ν : Measure (BandMatrix W r)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (a : Site W ℓ) (b : Site W r) (ha : R a.1 a.1) (hb : S b.1 b.1) (z : ℂ) (k : ℕ)
    (T : GaussianPinnedSample R a → GaussianPinnedSample S b)
    (hT : MeasurePreserving T (gaussianPinnedSampleLaw R a μ) (gaussianPinnedSampleLaw S b ν))
    (C : ℝ) (hC : 0≤C)
    (hBound : (∫⁻ p, ENNReal.ofReal |gaussianPinnedSampleWeight R z a k p-
        gaussianPinnedSampleWeight S z b k (T p)| ∂gaussianPinnedSampleLaw R a μ)≤ENNReal.ofReal C) :
    |pinnedWeightMean R μ a k z-pinnedWeightMean S ν b k z|≤C/Real.pi := by
  let ρ := gaussianPinnedSampleLaw R a μ
  let ρ' := gaussianPinnedSampleLaw S b ν
  let F := gaussianPinnedSampleWeight R z a k
  let G := gaussianPinnedSampleWeight S z b k
  let D (p : GaussianPinnedSample R a) := F p-G (T p)
  have hF : Integrable F ρ := integrable_gaussianPinnedSampleWeight R z a ha k ρ
  have hG : Integrable G ρ' := integrable_gaussianPinnedSampleWeight S z b hb k ρ'
  have hGT' : Integrable G (ρ.map T) := hT.map_eq.symm ▸ hG
  have hGT : Integrable (G ∘ T) ρ := hGT'.comp_measurable hT.measurable
  have hD : Integrable D ρ := hF.sub hGT
  have hMap : (∫ q, G q ∂ρ')=∫ p, G (T p) ∂ρ := by
    have hEq : ρ.map T=ρ' := hT.map_eq
    rw [← hEq]
    exact integral_map hT.measurable.aemeasurable hGT'.aestronglyMeasurable
  have hAbs : (∫ p, |D p| ∂ρ)≤C := by
    have hI : Integrable (fun p ↦ |D p|) ρ := by simpa only [Real.norm_eq_abs] using hD.norm
    apply (ENNReal.ofReal_le_ofReal_iff hC).mp
    rw [ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ abs_nonneg _)]
    exact hBound
  change |(∫ p, F p ∂ρ)/Real.pi-(∫ q, G q ∂ρ')/Real.pi|≤_
  have hSub : (∫ p, D p ∂ρ)=(∫ p, F p ∂ρ)-(∫ p, G (T p) ∂ρ) :=
    integral_sub hF hGT
  rw [← sub_div,abs_div,abs_of_pos Real.pi_pos,hMap,← hSub]
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  refine le_trans ?_ hAbs
  simpa only [Real.norm_eq_abs,D,Function.comp_apply] using (norm_integral_le_integral_norm (μ := ρ) D)

theorem ae_finiteRingDensity_toReal_eq_pinnedWeightMean (hW : 0<W) (hℓ : 4≤ℓ) (a : Site W ℓ) :
    (fun z ↦ (finiteRingDensity W ℓ z).toReal) =ᵐ[(volume : Measure ℂ)] pinnedWeightMean Adjacent (matrixLaw W ℓ) a 1 := by
  have h := ae_boxRowInverseWeightDensity_eq_pinnedWeightMean Adjacent (matrixLaw W ℓ) hW
    (fun _ ↦ Or.inl rfl) a 1 (ae_charpoly_separable hW) (ae_charpoly_coprime_principalMinors hW hℓ)
    (matrixLaw_eq_map_splitBoxRow W ℓ a)
  filter_upwards [(ae_finiteRingDensity_eq_rowInverseWeight hW hℓ a).trans h] with z hz
  rw [hz,ENNReal.toReal_ofReal (pinnedWeightMean_nonneg _ _ _ _ _)]

theorem abs_pinnedWeightMean_open_interval_sub_le (hW : 0<W) (z : ℂ) (hz : ‖z‖≤1)
    (s : ℕ) (hr : s+r≤ℓ)
    (a : Site W r) (ha : 0<blockDistanceToIntervalEnds a.1)
    (k : ℕ) (hk : 1≤k) (hk' : k≤2) {q C c : ℝ}
    (hq : 0<q) (hq' : q≤1/2) (hC : 0<C) (hc : 0<c)
    (hSub : BoxMinorEntryDecay (openMatrixLaw W r) openBlockDistance z a q C c)
    (hFull : BoxMinorEntryDecay (openMatrixLaw W ℓ) openBlockDistance z (boxIntervalSiteEmbedding W s hr a) q C c) :
    |pinnedWeightMean OpenAdjacent (openMatrixLaw W ℓ) (boxIntervalSiteEmbedding W s hr a) k z-
      pinnedWeightMean OpenAdjacent (openMatrixLaw W r) a k z|≤
      pinnedWeightLocalityPrefactor W k C c*Real.exp (-(((c/12)/W)*(blockDistanceToIntervalEnds a.1-1:ℕ))/16)/Real.pi := by
  let e := boxIntervalSiteEmbedding W s hr
  have hAdj (y : Site W r) : OpenAdjacent (e a).1 (e y).1 ↔ OpenAdjacent a.1 y.1 :=
    openAdjacent_boxInterval_iff s hr a.1 y.1
  have hNoCut (v : RestrictionExterior e) : ¬OpenAdjacent (e a).1 v.val.1 := fun hv ↦
    interior_not_intervalBoundary ha (openAdjacent_intervalExterior_boundary s hr a v hv)
  let T := gaussianPinnedSampleRestrict OpenAdjacent e a hAdj hNoCut
  have hMap : MeasurePreserving (fun A : BandMatrix W ℓ ↦ A.submatrix e e)
      (openMatrixLaw W ℓ) (openMatrixLaw W r) :=
    ⟨(continuous_id.matrix_submatrix e e).measurable,openMatrixLaw_map_boxInterval W s hr⟩
  have hT := measurePreserving_gaussianPinnedSampleRestrict OpenAdjacent (openMatrixLaw W ℓ) (openMatrixLaw W r)
    e a hAdj hNoCut hMap
  have hK : 0≤pinnedWeightLocalityPrefactor W k C c := by
    unfold pinnedWeightLocalityPrefactor pinnedVectorPrefactor pinnedWeightDecaySumBound
    positivity
  exact abs_pinnedWeightMean_sub_le_of_coupling OpenAdjacent OpenAdjacent (openMatrixLaw W ℓ) (openMatrixLaw W r)
    (e a) a (Or.inl rfl) (Or.inl rfl) z k T hT _ (mul_nonneg hK (Real.exp_nonneg _))
    (lintegral_openIntervalGaussianPinnedTraceWeight_sub_le hW z hz s hr a ha k hk hk' hq hq' hC hc hSub hFull)

theorem abs_pinnedWeightMean_ring_interval_sub_le (hW : 0<W) (z : ℂ) (hz : ‖z‖≤1)
    (s : ℕ) (hr : s+r≤m+3) (hr' : r<m+3)
    (a : Site W r) (ha : 0<blockDistanceToIntervalEnds a.1)
    (k : ℕ) (hk : 1≤k) (hk' : k≤2) {q C c : ℝ}
    (hq : 0<q) (hq' : q≤1/2) (hC : 0<C) (hc : 0<c)
    (hSub : BoxMinorEntryDecay (openMatrixLaw W r) openBlockDistance z a q C c)
    (hFull : BoxMinorEntryDecay (matrixLaw W (m+3)) cyclicBlockDistance z (boxIntervalSiteEmbedding W s hr a) q C c) :
    |pinnedWeightMean Adjacent (matrixLaw W (m+3)) (boxIntervalSiteEmbedding W s hr a) k z-
      pinnedWeightMean OpenAdjacent (openMatrixLaw W r) a k z|≤
      pinnedWeightLocalityPrefactor W k C c*Real.exp (-(((c/12)/W)*(blockDistanceToIntervalEnds a.1-1:ℕ))/16)/Real.pi := by
  let e := boxIntervalSiteEmbedding W s hr
  have hAdj (y : Site W r) : Adjacent (e a).1 (e y).1 ↔ OpenAdjacent a.1 y.1 :=
    adjacent_boxInterval_iff s hr hr' a.1 y.1
  have hNoCut (v : RestrictionExterior e) : ¬Adjacent (e a).1 v.val.1 := fun hv ↦
    interior_not_intervalBoundary ha (adjacent_intervalExterior_boundary s hr a v hv)
  let T := gaussianPinnedSampleRestrict Adjacent e a hAdj hNoCut
  have hMap : MeasurePreserving (fun A : BandMatrix W (m+3) ↦ A.submatrix e e)
      (matrixLaw W (m+3)) (openMatrixLaw W r) :=
    ⟨(continuous_id.matrix_submatrix e e).measurable,matrixLaw_map_boxInterval W s hr hr'⟩
  have hT := measurePreserving_gaussianPinnedSampleRestrict Adjacent (matrixLaw W (m+3)) (openMatrixLaw W r)
    e a hAdj hNoCut hMap
  have hK : 0≤pinnedWeightLocalityPrefactor W k C c := by
    unfold pinnedWeightLocalityPrefactor pinnedVectorPrefactor pinnedWeightDecaySumBound
    positivity
  exact abs_pinnedWeightMean_sub_le_of_coupling Adjacent OpenAdjacent (matrixLaw W (m+3)) (openMatrixLaw W r)
    (e a) a (Or.inl rfl) (Or.inl rfl) z k T hT _ (mul_nonneg hK (Real.exp_nonneg _))
    (lintegral_ringIntervalGaussianPinnedTraceWeight_sub_le hW z hz s hr hr' a ha k hk hk' hq hq' hC hc hSub hFull)

end NHBandPoisson
