module

public import NHBandPoisson.EigenvectorCorrelation
public import NHBandPoisson.PinnedChartNoncritical

/-! Proposition 3.6 for the periodic Gaussian box and the corresponding
correlation estimate for the ordinary open chain. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators Matrix

namespace NHBandPoisson

set_option maxHeartbeats 1800000 in
theorem proposition3_6_ring_and_open {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ p>0, ∃ C>0, ∃ c>0,
      (∀ W ℓ : ℕ, ∀ hW : 0<W, ∀ hℓ : 0<ℓ,
        BoxSpatialCorrelationBound (openMatrixLaw W ℓ) (firstBandSite hW hℓ) openSiteDistance δ p C c) ∧
      (∀ W m : ℕ, ∀ hW : 0<W, ∀ hℓ : 4≤m+3,
        BoxSpatialCorrelationBound (matrixLaw W (m+3))
          (firstBandSite hW (by omega : 0<m+3))
          (@cyclicSiteDistance W (m+3) ⟨(Nat.mul_pos (by omega) hW).ne'⟩) δ p C c) := by
  obtain ⟨q,hq,hq',C,hC,c,hc,hMinor⟩ := exists_siteMinor_spatialDecay_allWidths hδ hδ'.le
  obtain ⟨A,hA,hInverse⟩ := exists_pinnedSecondMoment_le_polynomial hδ hδ'.le
  have hq₂ : q≤1/2 := by linarith
  refine ⟨q/24,by positivity,eigenvectorCorrelationConstant A C c,?_,c/96,by positivity,?_,?_⟩
  · unfold eigenvectorCorrelationConstant
    have : 0<max 1 C := zero_lt_one.trans_le (le_max_left _ _)
    positivity
  · intro W ℓ hW hℓ
    apply boxSpatialCorrelationBound_of_moments OpenAdjacent hW hℓ (fun _ ↦ Or.inl rfl)
      (openMatrixLaw W ℓ) (ae_openCharpoly_separable hW) (ae_openCharpoly_coprime_principalMinors hW)
      (openMatrixLaw_eq_map_splitBoxRow W ℓ) (firstBandSite hW hℓ) openBlockDistance openSiteDistance
      openBlockDistance_comm openBlockDistance_triangle openSiteDistance_le_blockDistance
      (fun b _ ht ↦ (sum_openBlockDecay_le b ht).trans (min_le_right ..))
      hq hq₂ hA.le hc
    · exact fun z hz ↦ (hInverse W hW z hz).1 ℓ
    · intro z hz a x s
      have hz₁ : ‖z‖≤1 := by
        change ‖z‖^2≤1-δ at hz
        nlinarith only [hδ,hz,norm_nonneg z]
      have h := lintegral_openGaussianPinnedVectors_spatial_le hW z hz₁ a x hq hq₂ hc ((hMinor W hW z hz).1 ℓ a)
      cases s
      · exact h.2
      · exact h.1
  · intro W m hW hℓ
    letI : NeZero ((m+3)*W) := ⟨(Nat.mul_pos (by omega) hW).ne'⟩
    have hℓ₀ : 0<m+3 := by omega
    apply boxSpatialCorrelationBound_of_moments Adjacent hW hℓ₀ (fun _ ↦ Or.inl rfl)
      (matrixLaw W (m+3)) (ae_charpoly_separable hW) (ae_charpoly_coprime_principalMinors hW hℓ)
      (matrixLaw_eq_map_splitBoxRow W (m+3)) (firstBandSite hW hℓ₀) cyclicBlockDistance cyclicSiteDistance
      cyclicBlockDistance_comm cyclicBlockDistance_triangle cyclicSiteDistance_le_blockDistance
      (fun b _ ht ↦ (sum_cyclicBlockDecay_le b ht).trans (min_le_right ..))
      hq hq₂ hA.le hc
    · exact fun z hz ↦ (hInverse W hW z hz).2 m
    · intro z hz a x s
      have hz₁ : ‖z‖≤1 := by
        change ‖z‖^2≤1-δ at hz
        nlinarith only [hδ,hz,norm_nonneg z]
      have h := lintegral_ringGaussianPinnedVectors_spatial_le hW z hz₁ a x hq hq₂ hc ((hMinor W hW z hz).2 m a)
      cases s
      · exact h.2
      · exact h.1

end NHBandPoisson
