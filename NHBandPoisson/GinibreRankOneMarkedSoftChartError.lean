module

public import NHBandPoisson.GinibreMicroscopicSoftGramChartError

/-! The Gram and angular chart errors remain exponentially small
after inserting a scaled rank-one mass mark. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

set_option maxHeartbeats 8900000 in
theorem exists_ginibreRankOneMarkedSoftChartError_le_inverse_width
    {δ r θ dRad : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hr : 0<r) (hθ : 0<θ) (hdRad : 0<dRad) (b : ℕ) :
    ∃ η W₀ : ℝ,0<η ∧ 1≤W₀ ∧
      ∀ {l n m : ℕ},3≤l+1 → W₀≤((1+n:ℕ):ℝ) → ((l+1:ℕ):ℝ)/((1+n:ℕ):ℝ)≤η →
      ∀ (d : (Fin 1⊕Fin m)≃Site (1+n) (l+1))
        (p : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
        (a : ℂ),‖a‖^2≤1-δ →
      let W := ((1+n:ℕ):ℝ)
      let L := ((l+1:ℕ):ℝ)
      let z : Fin 1→ℂ := fun _ ↦ a
      let J := Fin (l+1)
      let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W 1 1)
      let ν := Measure.pi (fun _ : J ↦ complexUnitaryHaar (Fin 1))
      let B := ENNReal.ofReal ((W*L)^b)
      (∀ᵐ u : ComplexUnitary (Fin 1⊕Fin m) ∂complexUnitaryHaar (Fin 1⊕Fin m),∀ v : FlagLowerEntry 1→ℂ,
        Integrable (fun x : (J→Matrix (Fin 1) (Fin 1) ℂ)×(J→ComplexUnitary (Fin 1)) ↦
          ginibreRingRedistributedIntegrand z (schurFlagUpperOfSpectral z v) (ginibreRingCanonicalAmplitude d u)
            (ginibreRingCanonicalComplement d u) x.1 x.2 n) (μ.prod ν)) ∧
      ∀ χ : (J→ComplexUnitary (Fin 1))→ℝ,Measurable χ → (∀ Y,χ Y∈Icc (0:ℝ) 1) →
        (∀ Y∉ginibreAngularFieldFailure θ,χ Y=1) →
        B*ginibreSchurHaarSoftGramError d p z (‖a‖^2) r ∅ χ≤2*ENNReal.ofReal W⁻¹ := by
  let t := (schurScalarCoercivityConstant/2)*min (r^2) r
  have ht : 0<t := mul_pos (half_pos schurScalarCoercivityConstant_pos) (lt_min (sq_pos_of_pos hr) hr)
  obtain ⟨η₁,W₁,hη₁,hW₁,H₁⟩ := exists_ginibreSchurCanonicalOutsideTube_integrable_and_le_inverse_width
    (k:=1) (by decide) hδ hδ' (R:=0) le_rfl hdRad hθ.le (t:=0) le_rfl (Or.inl hθ) b
  obtain ⟨η₂,W₂,hη₂,hW₂,H₂⟩ := exists_ginibreSchurCanonicalOutsideTube_integrable_and_le_inverse_width
    (k:=1) (by decide) hδ hδ' (R:=0) le_rfl hr (θ:=0) le_rfl ht.le (Or.inr ht) b
  refine ⟨min η₁ η₂,max W₁ W₂,lt_min hη₁ hη₂,hW₁.trans (le_max_left _ _),?_⟩
  intro l n m hL hW hRatio d p a ha W L z J μ ν B
  have ha₁ : ‖a‖≤1 := by nlinarith only [ha,hδ,norm_nonneg a]
  have hz (i : Fin 1) : ‖z i‖≤‖a‖ := le_rfl
  have hNear (i : Fin 1) : ‖z i-a‖≤0/Real.sqrt (W*L) := by simp [z]
  have hRadius : ‖a‖≤‖a‖+0/Real.sqrt (W*L) := by simp
  obtain ⟨hI,hSite⟩ := H₁ hL ((le_max_left _ _).trans hW) (hRatio.trans (min_le_left _ _))
    d p a z ha₁ (norm_nonneg a) ha hz hRadius hNear
  obtain ⟨hI',hGram⟩ := H₂ hL ((le_max_right _ _).trans hW) (hRatio.trans (min_le_right _ _))
    d p a z ha₁ (norm_nonneg a) ha hz hRadius hNear
  refine ⟨hI,?_⟩
  intro χ hχ hRange hOne
  have hWpos : 0<1+n := by omega
  have hGram' := (ginibreSchurHaarOutsideGramChart_le_chartError d p hL z hr.le (‖a‖^2) _).trans
    (ginibreSchurHaarChartError_le_outsideSiteMass d p hWpos z (‖a‖^2) 0 t
      (measurableSet_ginibreWishartOperatorTubeFailure 1 r) (by simpa only [NNReal.coe_natCast] using hI'))
  refine (mul_le_mul' le_rfl
    (ginibreSchurHaarSoftGramError_le d p hL z (‖a‖^2) r θ MeasurableSet.empty χ hχ hRange hOne hI)).trans ?_
  rw [mul_add,two_mul]
  apply add_le_add
  · exact (mul_le_mul' le_rfl (ginibreSchurOutsideSiteHaarMass_mono d p z _ _ (‖a‖^2) θ 0
      (empty_subset (ginibreWishartOperatorTubeFailure 1 dRad)))).trans (by rw [mul_comm]; exact hSite)
  · exact (mul_le_mul' le_rfl hGram').trans (by rw [mul_comm]; exact hGram)

end NHBandPoisson
