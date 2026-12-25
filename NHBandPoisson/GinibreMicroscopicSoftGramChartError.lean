module

public import NHBandPoisson.GinibreSoftGramChartError
public import NHBandPoisson.GinibreMicroscopicBulkRadius

/-! In a fixed microscopic window the combined original Schur cutoff
error is uniform in the center and the test points. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 7600000 in
theorem exists_ginibreMicroscopicSoftGramChartError_of_radial_subset
    {δ V r θ dRad : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (hV : 0≤V) (hr : 0<r) (hθ : 0<θ) (hdRad : 0<dRad)
    (k : ℕ) :
    ∃ η W₀ : ℝ,0<η ∧ 1≤W₀ ∧
    ∀ {l n m : ℕ},3≤l+1 →
      let W : ℕ := k+1+n
      W₀≤(W:ℝ) → (l+1:ℝ)/W≤η →
      ∀ (d : (Fin (k+1)⊕Fin m)≃Site W (l+1))
        (p : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
        (a : ℂ),δ≤1-‖a‖^2 → ∀ u : Fin (k+1)→ℂ,‖u‖≤V →
        ∀ (D : Set (Matrix (Fin (k+1)) (Fin (k+1)) ℂ)),
        MeasurableSet D → D⊆ginibreWishartOperatorTubeFailure (k+1) dRad →
        ∀ χ : (Fin (l+1)→ComplexUnitary (Fin (k+1)))→ℝ,
        Measurable χ → (∀ Y,χ Y∈Icc (0:ℝ) 1) →
        (∀ Y∉ginibreAngularFieldFailure θ,χ Y=1) →
        let ρ := V/Real.sqrt ((W:ℝ)*(l+1:ℕ))
        let e := ‖a‖+ρ
        let z (i : Fin (k+1)) := crossoverMicroscopicTestPoint ((l+1:ℕ):ℝ) W a (u i)
        let J := Fin (l+1)
        let F := Fin (k+1)
        let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) (k+1) (k+1))
        let ν := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
        (∀ᵐ x : ComplexUnitary (F⊕Fin m) ∂complexUnitaryHaar (F⊕Fin m),
          ∀ t : FlagLowerEntry (k+1)→ℂ,
          Integrable (fun p : (J→Matrix F F ℂ)×(J→ComplexUnitary F) ↦
            ginibreRingRedistributedIntegrand z (schurFlagUpperOfSpectral z t)
              (ginibreRingCanonicalAmplitude d x) (ginibreRingCanonicalComplement d x) p.1 p.2 n)
            (μ.prod ν)) ∧
        ginibreSchurHaarSoftGramError d p z (e^2) r D χ≤
          2*ENNReal.ofReal ((W:ℝ)⁻¹) := by
  have hδ₂ : 0<δ/2 := half_pos hδ
  have hδ₂' : δ/2≤1 := by linarith
  obtain ⟨η₁,W₁,hη₁,hW₁,H₁⟩ :=
    exists_ginibreSchurCanonicalOutsideTube_integrable_and_le_inverse_width
      (Nat.succ_pos k) hδ₂ hδ₂' hV hdRad hθ.le (t:=0) le_rfl (Or.inl hθ) 0
  obtain ⟨η₂,W₂,hη₂,_,H₂⟩ :=
    exists_ginibreSchurHaarOutsideGramChart_le_inverse_width k hδ₂ hδ₂' hV hr
  obtain ⟨W₃,H₃⟩ := exists_ginibreMicroscopicBulkRadius hδ hδ' hV (k+1)
  refine ⟨min η₁ η₂,max W₁ (max W₂ (W₃:ℝ)),lt_min hη₁ hη₂,hW₁.trans (le_max_left _ _),?_⟩
  intro l n m hL W hWide hLw d p a ha u hu D hD hSub χ hχ hRange hOne ρ e z J F μ ν
  have hW : 0<W := by unfold W; omega
  have hW₃ : W₃≤W := by
    exact_mod_cast ((le_max_right W₂ (W₃:ℝ)).trans
      ((le_max_right W₁ (max W₂ (W₃:ℝ))).trans hWide))
  obtain ⟨ha₁,he,he',hz,hShift⟩ :=
    H₃ (L:=l+1) (W:=W) (by omega) hW₃ hW a ha u hu
  have hρ : e≤‖a‖+V/Real.sqrt ((W:ℝ)*((l+1:ℕ):ℝ)) := le_rfl
  obtain ⟨hInt,hSite⟩ := H₁ hL ((le_max_left _ _).trans hWide)
    (by simpa only [Nat.cast_succ] using hLw.trans (min_le_left _ _))
    d p a z ha₁ he he' hz hρ hShift
  have hGram := H₂ hL ((le_max_left _ _).trans ((le_max_right _ _).trans hWide))
    (by simpa only [Nat.cast_succ] using hLw.trans (min_le_right _ _))
    d p a z ha₁ he he' hz hρ hShift
  simp only [pow_zero,ENNReal.ofReal_one,mul_one] at hSite
  refine ⟨hInt,(ginibreSchurHaarSoftGramError_le d p hL z (e^2) r θ
    hD χ hχ hRange hOne hInt).trans ?_⟩
  rw [two_mul]
  exact add_le_add ((ginibreSchurOutsideSiteHaarMass_mono d p z _ _ (e^2) θ 0 hSub).trans hSite) hGram

set_option maxHeartbeats 7600000 in
theorem exists_ginibreMicroscopicSoftGramChartError_le_inverse_width
    {δ V r θ dRad : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (hV : 0≤V) (hr : 0<r) (hθ : 0<θ) (hdRad : 0<dRad)
    (k : ℕ) :
    ∃ η W₀ : ℝ,0<η ∧ 1≤W₀ ∧
    ∀ {l n m : ℕ},3≤l+1 →
      let W : ℕ := k+1+n
      W₀≤(W:ℝ) → (l+1:ℝ)/W≤η →
      ∀ (d : (Fin (k+1)⊕Fin m)≃Site W (l+1))
        (p : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
        (a : ℂ),δ≤1-‖a‖^2 → ∀ u : Fin (k+1)→ℂ,‖u‖≤V →
        ∀ χ : (Fin (l+1)→ComplexUnitary (Fin (k+1)))→ℝ,
        Measurable χ → (∀ Y,χ Y∈Icc (0:ℝ) 1) →
        (∀ Y∉ginibreAngularFieldFailure θ,χ Y=1) →
        let ρ := V/Real.sqrt ((W:ℝ)*(l+1:ℕ))
        let e := ‖a‖+ρ
        let z (i : Fin (k+1)) := crossoverMicroscopicTestPoint ((l+1:ℕ):ℝ) W a (u i)
        ginibreSchurHaarSoftGramError d p z (e^2) r (ginibreWishartOperatorTubeFailure (k+1) dRad) χ≤
          2*ENNReal.ofReal ((W:ℝ)⁻¹) := by
  obtain ⟨η,W₀,hη,hW₀,H⟩ :=
    exists_ginibreMicroscopicSoftGramChartError_of_radial_subset hδ hδ' hV hr hθ hdRad k
  refine ⟨η,W₀,hη,hW₀,?_⟩
  intro l n m hL W hWide hRatio d p a ha u hu χ hχ hRange hOne
  exact (H hL hWide hRatio d p a ha u hu _ (measurableSet_ginibreWishartOperatorTubeFailure _ _)
    Subset.rfl χ hχ hRange hOne).2

end NHBandPoisson
