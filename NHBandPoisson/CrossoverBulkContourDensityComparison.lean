module

public import NHBandPoisson.CrossoverBulkIntegratedCutoff
public import NHBandPoisson.CrossoverBulkPhysicalSignedHeight

/-! Identify the normalized signed contour error with the difference
between the finite divided density and the retained heat value. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {k l n m : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "P" => Fin l→HermitianMatrixCoordinates (k+1)
local notation "T" => FlagLowerEntry (k+1)→ℂ
local notation "Y" => J→ComplexUnitary F
local notation "X" => P×(T×Y)

set_option maxHeartbeats 9500000 in
theorem enorm_crossoverBulkDensity_sub_retained_eq_contour_error
    (e : (F⊕Fin m)≃Site (k+1+n) (l+1))
    (i₀ : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport e))
    (hN : k+1+m=(k+1+n)*(l+1)) (hL : 3≤l+1) {δ : ℝ}
    (s : ℂ) (hδ : 0<δ) (hδ₁ : δ≤1) (hBulk : ‖s‖^2≤1-δ)
    (hWide : 6*(Module.finrank ℝ (HermitianMatrixCoordinates (k+1))+(k+1)+1)≤k+1+n)
    {ε : ℝ} (hε : ε≠0) (d : F→ℂ) (hz : ∀ i,‖s+(ε:ℂ)*d i‖≤1)
    (rGram : ℝ) (AR : Set Y) (hAR : MeasurableSet AR)
    (hν₀ : ginibreFrameTrueTangentMeasure k l (k+1+n) (‖s‖^2) univ≠0)
    (hν₁ : ginibreFrameTrueTangentMeasure k l (k+1+n) (‖s‖^2) univ≠⊤) :
    let χ := crossoverBulkAngularHeightCutoff AR
    let W := k+1+n
    let N := W*(l+1)
    let q := ‖s‖^2
    let Δ := (ginibreTangentFourierDeterminant l q : ℂ)^Fintype.card (F×F)
    let K := (complexWishartDensityConstant (k+1) n)^(l+1)*
      (complexWishartDensityConstant (k+1) (N-(k+1)))⁻¹
    let pref := schurFlagReferenceVolumeFactor N (k+1)*(((W:ℝ)/Real.pi)^((k+1)*N)*K.toReal)*
      Real.exp (-(W:ℝ)*q*(k+1:ℝ)*(l+1:ℝ))
    let scale := (ginibreMicroscopicDividedScale (k+1) N:ℂ)
    let ν := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
    let Ω := (volume : Measure P).prod ((volume : Measure T).prod ν)
    let z (i : F) := s+(ε:ℂ)*d i
    let C₀ (t : T) := schurFlagUpperOfSpectral (fun i ↦ (ε:ℂ)*d i) t
    let weight (x : X) := (crossoverSourcePositiveTranslatedHaarWeight W s (C₀ x.2.1) x.1).toReal
    let raw (x : X) := (weight x:ℂ)*(crossoverBulkHaarOriginalRadialMark n z x.1 x.2.1 x.2.2/Δ)
    let bulk (x : P) := crossoverSourcePositiveHaarChartBack x
    let gram (x : P) := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout (bulk x)))
    let domain := (gram ⁻¹' ginibreGramIncrementChart k l rGram) ×ˢ
      ((univ : Set T) ×ˢ (ginibreCyclicHeightIncrements ⁻¹' AR))
    let ret := domain.indicator (fun x : X ↦ (weight x:ℂ)*
      (crossoverBulkHaarPhysicalContourMark n s ε d Finset.univ ∅ x.1 x.2.1 x.2.2/Δ))
    Integrable raw Ω → Integrable ret Ω →
    ‖(((schurFlagFiniteDividedDensity e i₀ z).toReal:ℂ)-ginibreSchurHaarTranslatedDividedValue e i₀ z rGram χ)/scale‖ₑ =
      ‖(pref:ℂ)*Δ/scale‖ₑ*‖(∫ x,raw x ∂Ω)-(∫ x,ret x ∂Ω)‖ₑ := by
  classical
  intro χ W N q Δ K pref scale ν Ω z C₀ weight raw bulk gram domain ret hRaw hRet
  have hΔ : Δ≠0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
    (ginibreTangentFourierDeterminant_pos (sq_nonneg ‖s‖) hδ hδ₁ hBulk l).ne')
  have hSource : (fun i ↦ z i-s)=(fun i ↦ (ε:ℂ)*d i) := by
    funext i
    unfold z
    ring
  have hFubini (f : X→ℂ) (hf : Integrable f Ω) :
      (∫ x,f x ∂Ω) = ∫ y : P,∫ t : T,∫ Y₀ : Y,f (y,(t,Y₀)) ∂ν := by
    rw [integral_prod _ hf]
    refine integral_congr_ae ?_
    filter_upwards [hf.prod_right_ae] with y hy
    exact integral_prod _ hy
  have hCell (y : P) (t : T) (Y₀ : Y) :
      Δ*ret (y,(t,Y₀)) =
        (weight (y,(t,Y₀)):ℂ)*
          (if gram y∈ginibreGramIncrementChart k l rGram then
            (χ Y₀:ℂ)*crossoverBulkHaarPhysicalContourMark n s ε d Finset.univ ∅ y t Y₀ else 0) := by
    have hQ : ∀ x : ℂ,Δ*(↑(weight (y,(t,Y₀)))*(x/Δ))=↑(weight (y,(t,Y₀)))*x := by
      intro x
      field_simp [hΔ]
    unfold ret χ crossoverBulkAngularHeightCutoff
    by_cases hy : gram y∈ginibreGramIncrementChart k l rGram
    · by_cases hY : ginibreCyclicHeightIncrements Y₀∈AR
      · have hMem : (y,(t,Y₀))∈domain := ⟨hy,mem_univ _,hY⟩
        rw [indicator_of_mem hMem,ite_eq_left hy,indicator_of_mem hY]
        simp only [Complex.ofReal_one,one_mul]
        exact hQ _
      · have hMem : (y,(t,Y₀))∉domain := fun hh ↦ hY hh.2.2
        rw [indicator_of_notMem hMem,ite_eq_left hy,indicator_of_notMem hY]
        simp
    · have hMem : (y,(t,Y₀))∉domain := fun hh ↦ hy hh.1
      rw [indicator_of_notMem hMem,ite_eq_right hy]
      simp
  have hF₀ :
      ((schurFlagFiniteDividedDensity e i₀ z).toReal:ℂ) = (pref:ℂ)*Δ*(∫ x,raw x ∂Ω) := by
    rw [coe_toReal_schurFlagFiniteDividedDensity_eq_translatedPositiveHaarCoarea
      e i₀ hN hL s hδ hδ₁ (by linarith only [hBulk]) hWide z hz hν₀ hν₁, hFubini raw hRaw,mul_assoc (pref:ℂ) Δ]
    apply congrArg ((pref:ℂ)*·)
    simp_rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ integral_congr_ae (ae_of_all _ fun t ↦ ?_))
    dsimp only
    rw [hSource,ginibreSchurGramSoftRetainedMoment_all_eq_HaarOriginalRadialMark,Complex.real_smul,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun Y₀ ↦ ?_)
    change (weight (y,(t,Y₀)):ℂ)*crossoverBulkHaarOriginalRadialMark n z y t Y₀=Δ*raw (y,(t,Y₀))
    unfold raw
    field_simp [hΔ]
  have hF₁ :
      ginibreSchurHaarTranslatedDividedValue e i₀ z rGram χ = (pref:ℂ)*Δ*(∫ x,ret x ∂Ω) := by
    rw [ginibreSchurHaarTranslatedDividedValue_eq_translatedPositiveHaarCoarea
      e i₀ hL s hδ hδ₁ (by linarith only [hBulk]) z rGram χ (measurable_crossoverBulkAngularHeightCutoff hAR)
      hν₀ hν₁,hFubini ret hRet,mul_assoc (pref:ℂ) Δ]
    apply congrArg ((pref:ℂ)*·)
    simp_rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ integral_congr_ae (ae_of_all _ fun t ↦ ?_))
    dsimp only
    rw [hSource]
    change _ • (if gram y∈ginibreGramIncrementChart k l rGram then
      ginibreSchurGramTranslatedMoment z n χ (gram y) t else 0) =
      ∫ Y₀,Δ*ret (y,(t,Y₀)) ∂ν
    have hI := ginibreSchurGramTranslatedMoment_eq_HaarPhysicalContourMark n s ε hε d y t χ
    change ginibreSchurGramTranslatedMoment z n χ (gram y) t=_ at hI
    rw [hI]
    by_cases hy : gram y∈ginibreGramIncrementChart k l rGram
    · rw [ite_eq_left hy,Complex.real_smul,← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun Y₀ ↦ ?_)
      simpa only [ite_eq_left hy] using (hCell y t Y₀).symm
    · rw [ite_eq_right hy,smul_zero]
      refine (integral_eq_zero_of_ae (ae_of_all _ fun Y₀ ↦ ?_)).symm
      change Δ*ret (y,(t,Y₀))=0
      rw [hCell,ite_eq_right hy,mul_zero]
  rw [hF₀,hF₁,← mul_sub,mul_div_right_comm,enorm_mul]

end NHBandPoisson
