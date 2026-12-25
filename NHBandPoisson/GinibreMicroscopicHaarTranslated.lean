module

public import NHBandPoisson.GinibreHaarTranslatedDivided
public import NHBandPoisson.GinibreMicroscopicSoftGramChartError
public import NHBandPoisson.GinibreRadialContourInverseWidth
public import NHBandPoisson.SchurFlagCoareaRegularity

/-! The original divided density is approximated by the smoothly
cut off translated Wishart integral across the full microscopic window. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 8900000 in
theorem exists_ginibreMicroscopicHaarTranslatedDivided_le
    {δ V : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hV : 0≤V) (k : ℕ) :
    ∃ Θ>0,∀ {r θ dRad : ℝ},0<r → 0<θ → 0<dRad →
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
          ginibreSchurHaarTranslatedDividedValue d p z r χ‖ₑ≤3*ENNReal.ofReal ((W:ℝ)⁻¹) := by
  obtain ⟨Θ,η₂,W₂,hΘ,hη₂,_,H₂⟩ :=
    exists_ginibreMicroscopicRadialContourError_le_inverse_width hδ hδ' hV (k+1) (Nat.succ_pos k)
  refine ⟨Θ,hΘ,?_⟩
  intro r θ dRad hr hθ hdRad
  obtain ⟨η₁,W₁,hη₁,hW₁,H₁⟩ :=
    exists_ginibreMicroscopicSoftGramChartError_of_radial_subset hδ hδ' hV hr hθ hdRad k
  let w := Module.finrank ℝ (HermitianMatrixCoordinates (k+1))+(k+1)+1
  refine ⟨min η₁ η₂,max W₁ (max W₂ ((6*w:ℕ):ℝ)),lt_min hη₁ hη₂,
    hW₁.trans (le_max_left _ _),?_⟩
  intro l n m hL W hWide hRatio d p a ha u hu ε hε χ hχ hI hOne hCut z
  let qRad := (‖a‖+V/Real.sqrt ((W:ℝ)*((l+1:ℕ):ℝ)))^2
  obtain ⟨hInt,hSoft⟩ := H₁ hL ((le_max_left _ _).trans hWide)
    (hRatio.trans (min_le_left _ _)) d p a ha u hu ∅ MeasurableSet.empty (empty_subset _) χ hχ hI hOne
  have hContour := H₂ hL ((le_max_left _ _).trans ((le_max_right _ _).trans hWide))
    (hRatio.trans (min_le_right _ _)) d p a ha u hu ε hε
  have hW : 0<W := by unfold W; omega
  have hw : 6*w≤W := Nat.cast_le.mp
    ((le_max_right _ _).trans ((le_max_right _ _).trans hWide))
  have hH := lintegral_schurFlagHaarCovarianceReciprocal_ne_top d hL hw
    (show k+1≤2*w by unfold w; omega)
    (show Module.finrank ℝ (HermitianMatrixCoordinates (k+1))<w+(k+1) by unfold w; omega)
  have hFin := schurFlagFiniteDividedDensity_ne_top_of_HaarMoment d p hW hH z
  have hN : (k+1)+m=W*(l+1) := by
    simpa only [Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,Nat.mul_comm] using Fintype.card_congr d
  have h := enorm_ginibreFiniteDividedDensity_sub_HaarTranslated_le d p hN z qRad r ε χ hχ hI hCut hFin
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hSoft)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hContour) hInt
  exact h.trans ((add_le_add hSoft hContour).trans_eq (by rw [← add_one_mul]; norm_num [W]))

end NHBandPoisson
