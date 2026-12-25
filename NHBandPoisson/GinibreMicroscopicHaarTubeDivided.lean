module

public import NHBandPoisson.GinibreHaarTranslatedTubeComparison
public import NHBandPoisson.GinibreMicroscopicRadialTubeTail
public import NHBandPoisson.GinibreMicroscopicHaarTranslated

/-! The original microscopic divided density approximates the
translated Haar integral on the bounded Wishart tube. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 5000000 in
theorem exists_ginibreMicroscopicHaarTranslatedTubeDivided_le
    {δ V : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hV : 0≤V) (k : ℕ) :
    ∃ Θ>0,∀ {rGram θ r : ℝ},0<rGram → 0<θ → 0<r →
    ∃ η W₀ : ℝ,0<η ∧ 1≤W₀ ∧
    ∀ {l n m : ℕ},3≤l+1 →
      let W := k+1+n
      W₀≤(W:ℝ) → (l+1:ℝ)/W≤η →
      ∀ (d : (Fin (k+1)⊕Fin m)≃Site W (l+1))
        (p : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
        (a : ℂ),δ≤1-‖a‖^2 → ∀ u : Fin (k+1)→ℂ,‖u‖≤V →
        ∀ ε≤Θ^2,∀ χ : (Fin (l+1)→ComplexUnitary (Fin (k+1)))→ℝ,
        Measurable χ → (∀ Y,χ Y∈Icc (0:ℝ) 1) →
        (∀ Y∉ginibreAngularFieldFailure θ,χ Y=1) →
        (∀ Y∈ginibreAngularFieldFailure ε,χ Y=0) →
        let z (i : Fin (k+1)) := crossoverMicroscopicTestPoint ((l+1:ℕ):ℝ) W a (u i)
        ‖((schurFlagFiniteDividedDensity d p z).toReal:ℂ)-
          ginibreSchurHaarTranslatedTubeDividedValue d p z rGram r χ‖ₑ≤4*ENNReal.ofReal ((W:ℝ)⁻¹) := by
  obtain ⟨Θ₁,hΘ₁,H₁⟩ := exists_ginibreMicroscopicHaarTranslatedDivided_le hδ hδ' hV k
  obtain ⟨Θ₂,hΘ₂,H₂⟩ := exists_ginibreMicroscopicHaarTranslatedTubeError_le_inverse_width hδ hδ' hV k
  let Θ := min Θ₁ Θ₂
  have hΘ : 0<Θ := lt_min hΘ₁ hΘ₂
  refine ⟨Θ,hΘ,?_⟩
  intro rGram θ r hGram hθ hr
  obtain ⟨η₁,W₁,hη₁,hW₁,H₁⟩ := H₁ hGram hθ hr
  obtain ⟨η₂,W₂,hη₂,_,H₂⟩ := H₂ hr
  refine ⟨min η₁ η₂,max W₁ W₂,lt_min hη₁ hη₂,hW₁.trans (le_max_left _ _),?_⟩
  intro l n m hL W hWide hRatio d p a ha u hu ε hε χ hχ hRange hOne hCut z
  have hε₁ : ε≤Θ₁^2 := hε.trans (pow_le_pow_left₀ hΘ.le (min_le_left _ _) _)
  have hε₂ : ε≤Θ₂^2 := hε.trans (pow_le_pow_left₀ hΘ.le (min_le_right _ _) _)
  have h₁ := H₁ hL ((le_max_left _ _).trans hWide) (hRatio.trans (min_le_left _ _))
    d p a ha u hu ε hε₁ χ hχ hRange hOne hCut
  have h₂ := H₂ hL ((le_max_right _ _).trans hWide) (hRatio.trans (min_le_right _ _)) d p a ha u hu ε hε₂
  have hTube := (enorm_ginibreHaarTranslatedDivided_sub_tube_le d p z rGram r ε χ hχ hRange hCut).trans h₂
  have h := edist_triangle ((schurFlagFiniteDividedDensity d p z).toReal:ℂ)
    (ginibreSchurHaarTranslatedDividedValue d p z rGram χ)
    (ginibreSchurHaarTranslatedTubeDividedValue d p z rGram r χ)
  simp only [edist_eq_enorm_sub] at h
  exact h.trans ((add_le_add h₁ hTube).trans_eq (by rw [← add_one_mul]; norm_num [W]))

end NHBandPoisson
