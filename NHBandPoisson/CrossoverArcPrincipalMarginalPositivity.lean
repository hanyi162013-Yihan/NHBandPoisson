module

public import NHBandPoisson.CrossoverArcPhysicalWindingPositivity
public import NHBandPoisson.CrossoverArcCompanionMarginalMass

/-! Transfer nonnegativity from Haar Schur pins to Lebesgue-almost every
free amplitude. The signed principal angular marginal then equals its
positive part, including at finite width. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "X" => Fin l → ℝ

theorem ae_crossoverArcPhysicalSignedWindingMoment_free_nonneg
    (hl : 3 ≤ l+1) (k : ℕ) (a g : J → ℂ) (hg : ∃ i, g i ≠ 0) (w : ℂ) :
    ∀ᵐ x : X, 0 ≤ (crossoverArcPhysicalSignedWindingMoment k (crossoverRankOneFreeArray x) a g w).re := by
  let m := l+(l+1)*k
  have hSize : (l+1)*(1+k)=m+1 := by unfold m; ring
  let d := schurFlagRingLayout hSize (Nat.add_comm 1 m)
  let q := schurFlagRingPivots d (by omega : 1≤1+k)
  let W (b : J → ℝ) := (crossoverArcPhysicalSignedWindingMoment k b a g w).re
  let B (s : J → ℝ) := logMassIncrements (Real.log ∘ s)
  let T := normalizeCoordinateWeights (W := l+1) ∘ pinnedProfileMass (k := l)
  let f := ringFreeIncrements ∘ pinnedIncrementEquiv l
  have hW : Measurable W := Complex.continuous_re.measurable.comp
    (measurable_crossoverArcPhysicalSignedWindingMoment hl k a g w)
  have hB : Measurable B := measurable_pi_iff.mpr fun i ↦
    (Real.measurable_log.comp (measurable_pi_apply _)).sub (Real.measurable_log.comp (measurable_pi_apply i))
  have hT : Measurable T := (measurable_normalizeCoordinateWeights _).comp continuous_pinnedProfileMass.measurable
  have hSet : MeasurableSet {s : J→ℝ | 0 ≤ W (B s)} := measurableSet_le measurable_const (hW.comp hB)
  have hHaar : ∀ᵐ s ∂(complexUnitaryHaar (Fin 1⊕Fin m)).map (crossoverRankOneSchurBlockMass d), 0 ≤ W (B s) := by
    apply (ae_map_iff (measurable_crossoverRankOneSchurBlockMass d).aemeasurable hSet).mpr
    filter_upwards [ae_haarFlag_rowPivots_ne_zero (schurFlagSupportedPivotEmbedding _ q),
      ae_schurFlagRingBlockMass_posDef d (by omega : 0<1+k) (by omega : 1≤1+k)] with u hu hs
    exact crossoverArcPhysicalSignedWindingMoment_schur_nonneg hl d q g a w u hg hs hu
  rw [map_crossoverRankOneSchurBlockMass_eq_pinned d] at hHaar
  have hPinned := (ae_map_iff hT.aemeasurable hSet).mp hHaar
  have hVol := (ae_withDensity_iff (measurable_pinnedGammaProfileDensity k l)).mp hPinned
  have hf : MeasurePreserving f volume volume := measurePreserving_ringFreeIncrements_pinned l
  have hFree : MeasurableSet {x : X | 0 ≤ W (crossoverRankOneFreeArray x)} :=
    measurableSet_le measurable_const (hW.comp continuous_crossoverRankOneFreeArray.measurable)
  rw [← hf.map_eq]
  apply (ae_map_iff hf.measurable.aemeasurable hFree).mpr
  filter_upwards [hVol] with x hx
  have hSum : 0 < ∑ i : J, pinnedProfileMass x i :=
    Finset.sum_pos (fun i _ ↦ by rw [pinnedProfileMass_eq_exp]; positivity) Finset.univ_nonempty
  have hD : pinnedGammaProfileDensity k l x ≠ 0 := by
    unfold pinnedGammaProfileDensity
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by simp)) ?_) ?_
    · exact_mod_cast Nat.factorial_ne_zero _
    · exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have h := hx hD
  change 0 ≤ W (logMassIncrements (Real.log ∘ normalizeCoordinateWeights (pinnedProfileMass x))) at h
  rw [logMassIncrements_normalized_pinnedProfileMass] at h
  change 0 ≤ W (crossoverRankOneFreeArray (ringFreeIncrements (pinnedIncrementEquiv l x)))
  rwa [crossoverRankOneFreeArray_ringFreeIncrements]

theorem ae_crossoverArcCompanionPrincipalAngularMarginal_nonneg (hl : 3 ≤ l+1) (k : ℕ)
    (a g : J → ℂ) (hg : ∃ i, g i ≠ 0) (w gauge : ℂ) :
    ∀ᵐ x : X, 0 ≤ (crossoverArcCompanionAngularMarginal k a g w gauge
      crossoverPinnedRankOnePrincipalChart x).re := by
  filter_upwards [ae_crossoverArcPhysicalSignedWindingMoment_free_nonneg hl k a g hg w] with x hx
  have h := crossoverArcPrincipalAngularMarginal_scaled_re (by omega) k a g w gauge x
  dsimp only at h
  have hScale : 0 < ((2*Real.pi)⁻¹)^l := by positivity
  exact nonneg_of_mul_nonneg_right (h.trans_ge (mul_nonneg (by positivity) hx)) hScale

theorem crossoverArcCompanionPrincipalMarginalNegativeMass_eq_zero (hl : 3 ≤ l+1) (k : ℕ)
    (a g : J → ℂ) (hg : ∃ i, g i ≠ 0) (w gauge : ℂ) :
    crossoverArcCompanionMarginalNegativeMass k a g w gauge crossoverPinnedRankOnePrincipalChart = 0 := by
  unfold crossoverArcCompanionMarginalNegativeMass
  rw [integral_eq_zero_of_ae,zero_div]
  filter_upwards [ae_crossoverArcCompanionPrincipalAngularMarginal_nonneg hl k a g hg w gauge] with x hx
  exact max_eq_right (neg_nonpos.mpr hx)

end NHBandPoisson
