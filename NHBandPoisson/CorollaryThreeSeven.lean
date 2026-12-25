module

public import NHBandPoisson.SimultaneousEigenvectorEnvelopes

/-! Corollary 3.7 on the ring and its open-chain counterpart, with an
arbitrary ambient size at least the size of the box. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem corollary3_7_ring_and_open {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ C>0, ∃ c>0, ∀ D : ℝ, 0<D →
      (∀ W ℓ : ℕ, 0<W → 0<ℓ → ∀ M≥W*ℓ,
        ∃ E : Set (BandMatrix W ℓ), MeasurableSet E ∧
          openMatrixLaw W ℓ Eᶜ≤ENNReal.ofReal (C*(M:ℝ)^(-D)) ∧
          ∀ A∈E,HasBulkEigenvectorEnvelopes openSiteDistance δ
            (Real.exp c*(M:ℝ)^(D+389)) c A) ∧
      (∀ W m : ℕ, ∀ hW : 0<W, 4≤m+3 → ∀ M≥W*(m+3),
        ∃ E : Set (BandMatrix W (m+3)), MeasurableSet E ∧
          matrixLaw W (m+3) Eᶜ≤ENNReal.ofReal (C*(M:ℝ)^(-D)) ∧
          ∀ A∈E,HasBulkEigenvectorEnvelopes
            (@cyclicSiteDistance W (m+3) ⟨(Nat.mul_pos (by omega) hW).ne'⟩) δ
            (Real.exp c*(M:ℝ)^(D+389)) c A) := by
  obtain ⟨p,hp,C,hC,c,hc,hOpen,hRing⟩ := proposition3_6_ring_and_open hδ hδ'
  refine ⟨4*C*Real.pi,by positivity,c/2,by positivity,?_⟩
  intro D hD
  constructor
  · intro W ℓ hW hℓ M hM
    apply exists_simultaneousEigenvectorEnvelope_event hW hℓ (firstBandSite hW hℓ) openSiteDistance
      (fun x y z ↦ openBlockDistance_triangle (linearSiteIndex W ℓ x) (linearSiteIndex W ℓ y) (linearSiteIndex W ℓ z))
      (fun x y h ↦ by
        have H := openSiteDistance_le_blockDistance x y
        rwa [h,openBlockDistance_self,zero_add,mul_one] at H)
      (openMatrixLaw W ℓ) (ae_openCharpoly_separable hW) (ae_openCharpoly_coprime_principalMinors hW)
      hδ.le hC.le hc.le hD (hOpen W ℓ hW hℓ) M hM
  · intro W m hW hL M hM
    let _ : NeZero ((m+3)*W) := ⟨(Nat.mul_pos (by omega) hW).ne'⟩
    let hℓ : 0<m+3 := by omega
    apply exists_simultaneousEigenvectorEnvelope_event hW hℓ (firstBandSite hW hℓ) cyclicSiteDistance
      (fun x y z ↦ cyclicBlockDistance_triangle
        (linearSiteIndex W (m+3) x) (linearSiteIndex W (m+3) y) (linearSiteIndex W (m+3) z))
      (fun x y h ↦ by
        have H := cyclicSiteDistance_le_blockDistance x y
        rwa [h,cyclicBlockDistance_self,zero_add,mul_one] at H)
      (matrixLaw W (m+3)) (ae_charpoly_separable hW) (ae_charpoly_coprime_principalMinors hW hL)
      hδ.le hC.le hc.le hD (hRing W m hW hL) M hM

end NHBandPoisson
