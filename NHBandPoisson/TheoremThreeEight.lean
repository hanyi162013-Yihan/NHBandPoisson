module

public import NHBandPoisson.OpenLineLocalization
public import NHBandPoisson.CorollaryThreeSeven
public import NHBandPoisson.LeastSingularTail

/-! The localization and spatial estimates in Theorem 3.8 for an ordinary open chain. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

structure OpenChainLocalizationBounds (δ : ℝ) : Prop where
  massLocalization :
    ∃ C>0, ∀ (m n : ℕ), ∀ z ∈ bulk δ, ∀ {ε : ℝ}, 0<ε → ε<1/2 →
      ENNReal.ofReal (1-ε) ≤ openRightPointwiseEigenlineKernel m n z
        (openLocalizedLineMarks (m+1) (n+1) C ε) ∧
      ENNReal.ofReal (1-ε) ≤ openLeftPointwiseEigenlineKernel m n z
        (openLocalizedLineMarks (m+1) (n+1) C ε)
  largeWidthResolvent :
    ∃ C>0, ∃ W₀ : ℕ, ∀ W≥W₀, 2≤W → ∀ z∈bulk δ, ∀ ℓ : ℕ, ∀ a b : Fin ℓ,
      boxResolventBlockMoment (openMatrixLaw W ℓ) a b z (3/4) ≤
        ENNReal.ofReal (C*(W:ℝ)^14*Real.exp (-(openBlockDistance a b:ℝ)/(64*(W:ℝ))))
  allWidthResolvent :
    ∃ p>0, p≤3/8 ∧ ∃ C>0, ∃ c>0, ∀ W : ℕ, 0<W → ∀ z∈bulk δ,
      ∀ ℓ : ℕ, ∀ a b : Fin ℓ, boxResolventBlockMoment (openMatrixLaw W ℓ) a b z p ≤
        blockMomentEnvelope W C c (openBlockDistance a b)
  leastSingularValue :
    ∃ C>0, ∃ W₀ : ℕ, ∀ W≥W₀, 2≤W → ∀ z∈bulk δ, ∀ ℓ : ℕ, ∀ t≥0,
      openMatrixLaw W ℓ (leastSingularSublevel W ℓ z t) ≤
        ENNReal.ofReal (C*(W:ℝ)^14*(ℓ:ℝ)*min (ℓ:ℝ) (1+(W:ℝ))*t^(3/2:ℝ))
  correlations :
    ∃ p>0, ∃ C>0, ∃ c>0, ∀ W ℓ : ℕ, ∀ hW : 0<W, ∀ hℓ : 0<ℓ,
      BoxSpatialCorrelationBound (openMatrixLaw W ℓ) (firstBandSite hW hℓ) openSiteDistance δ p C c
  simultaneousEnvelopes :
    ∃ C>0, ∃ c>0, ∀ D : ℝ, 0<D → ∀ W ℓ : ℕ, 0<W → 0<ℓ → ∀ M≥W*ℓ,
      ∃ E : Set (BandMatrix W ℓ), MeasurableSet E ∧
        openMatrixLaw W ℓ Eᶜ ≤ ENNReal.ofReal (C*(M:ℝ)^(-D)) ∧
        ∀ A∈E, HasBulkEigenvectorEnvelopes openSiteDistance δ (Real.exp c*(M:ℝ)^(D+389)) c A

/-- Theorem 3.8, with a nonwrapping interval and ordinary path distances. -/
theorem theorem3_8 {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) : OpenChainLocalizationBounds δ := by
  constructor
  · refine ⟨800000009,by norm_num,?_⟩
    intro m n z hz ε hε hε'
    have hZ : ‖z‖≤1 := by
      change ‖z‖^2≤1-δ at hz
      nlinarith only [hz,hδ,norm_nonneg z]
    exact ⟨openRightPointwiseEigenlineKernel_localized m n z hZ hε hε',
      openLeftPointwiseEigenlineKernel_localized m n z hZ hε hε'⟩
  · obtain ⟨C,hC,W₀,h⟩ := openBoxResolventBlockMoment_spatialDecay_largeWidth hδ hδ'.le
    exact ⟨C,hC,W₀,fun W hW h2 z hz ↦ h W hW h2 z hz⟩
  · obtain ⟨p,hp,hp',C,hC,c,hc,h⟩ := exists_gaussianBoxBlockDecay_allWidths hδ hδ'.le
    exact ⟨p,hp,hp',C,hC,c,hc,fun W hW ↦ (h W hW).1⟩
  · obtain ⟨C,hC,W₀,h⟩ := measure_open_leastSingularSublevel_largeWidth hδ hδ'.le
    refine ⟨128*C,by positivity,W₀,?_⟩
    intro W hW h2 z hz ℓ t ht
    refine (h W hW h2 z hz ℓ t ht).trans (ENNReal.ofReal_le_ofReal ?_)
    have hm : min (ℓ:ℝ) (2*(1+64*(W:ℝ))) ≤ 128*min (ℓ:ℝ) (1+(W:ℝ)) := by
      by_cases hℓ : (ℓ:ℝ) ≤ 1+(W:ℝ)
      · rw [min_eq_left hℓ]
        exact (min_le_left ..).trans (by nlinarith only [show 0≤(ℓ:ℝ) by positivity])
      · rw [min_eq_right (le_of_not_ge hℓ)]
        exact (min_le_right ..).trans (by linarith)
    calc
      _ ≤ C*(W:ℝ)^14*(ℓ:ℝ)*(128*min (ℓ:ℝ) (1+(W:ℝ)))*t^(3/2:ℝ) := by
        gcongr
      _ = _ := by ring
  · obtain ⟨p,hp,C,hC,c,hc,h,_⟩ := proposition3_6_ring_and_open hδ hδ'
    exact ⟨p,hp,C,hC,c,hc,h⟩
  · obtain ⟨C,hC,c,hc,h⟩ := corollary3_7_ring_and_open hδ hδ'
    exact ⟨C,hC,c,hc,fun D hD ↦ (h D hD).1⟩

end NHBandPoisson
