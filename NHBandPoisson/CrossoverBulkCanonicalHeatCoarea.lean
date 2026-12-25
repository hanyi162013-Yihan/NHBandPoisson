module

public import NHBandPoisson.CrossoverBulkCanonicalHeatMark

/-! The retained finite divided density is the canonical heat integral
with the exact finite rescaling of the microscopic source. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k l p m : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "Y" => J→G
local notation "V" => J×(F×F)→ℝ
local notation "X" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "C" => Fin l→HermitianMatrixCoordinates (k+1)
local notation "Q" => G×((J→M)×(Y×C))

set_option maxHeartbeats 8000000 in
theorem ginibreHaarTranslatedDividedValue_eq_canonicalFullWishartHeat
    (e : (F⊕Fin m)≃Site (k+1+p) (l+1))
    (i₀ : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport e))
    (hL : 3≤l+1) (a : ℂ) (u : F→ℂ) (hu : (diagonal u).trace=0)
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hBulk : ‖a‖^2≤1-δ)
    (hW : 4*(k+1:ℝ)/3+1≤((k+1+p:ℕ):ℝ)) (hp : 0<p) (ε r : ℝ)
    (hIn : ginibreTangentGramIncrementChart k l r⊆ginibreFrameClippingBox ε)
    (hK : (ginibreCyclicComplexRowCovariance l (‖a‖^2) ((k+1+p:ℕ):ℝ)).PosDef)
    (A : Set Y) (hA : MeasurableSet A) (Z : Y→V) (hZ : Measurable Z)
    (ν : Measure Y) [SFinite ν] (D : Y→ℝ≥0∞) (hD : Measurable D) (hOff : ∀ y∉A,D y=0)
    (h₀ : ginibreFrameTrueTangentMeasure k l (k+1+p) (‖a‖^2) univ≠0)
    (h₁ : ginibreFrameTrueTangentMeasure k l (k+1+p) (‖a‖^2) univ≠⊤)
    {c : ℝ≥0∞} (hc₀ : c≠0) (hc₁ : c≠⊤) {B : ℝ} (hB : 0≤B) :
    let W := (k+1)+p
    let q := ‖a‖^2
    let z (i : F) := crossoverMicroscopicTestPoint (l+1) W a (u i)
    let χ := crossoverBulkAngularHeightCutoff A
    let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))
    let H := complexUnitaryHaar F
    let T : Y→Y := (@ginibreProductExponential (k+1) J _) ∘ Z
    let P (y : Y) := compactPhaseCharacter 1 (ginibreCyclicOrdinaryAngularAction (finRotate (l+1)).symm
      (W:ℝ) q (ginibreCyclicCoordinateMatrix (Z y))).im
    let η := (ginibreFrameHierarchicalLaw l q (W:ℝ) hK (k+1)).withDensity
      (crossoverBulkPositiveClippedReferenceDensity ε q (W:ℝ))
    let N₀ := (H.prod (μ.prod (ν.prod η))).restrict (crossoverBulkHeatGramSector r)
    let f (x : Q) := Complex.exp (((W/((W:ℝ)-(k+1:ℕ)):ℝ):ℂ)*
      crossoverBulkCanonicalHeatExponent Z a u (W:ℝ) x)*crossoverBulkCanonicalHeatDeterminant Z a u (W:ℝ) x
    (∀ y∈A,ginibreOrderedFinProduct y=1 → ∀ v,
      let B₀ := ginibreRingOrdinaryAngularFactor (W:ℝ) p q (ginibreClosedHeightReadout v y)
      D y=ENNReal.ofReal ‖B₀‖ ∧ B₀≠0) →
    (ginibreClosedHaarIncrementMeasure (k+1) l).withDensity D=c • ν.map T →
    (∀ᵐ y ∂ν,∀ v,ginibreRingOrdinaryAngularPhase (W:ℝ) p q (ginibreClosedHeightReadout v (T y))=P y) →
    (∀ᵐ y ∂ν,∀ v i,IsUnit (ginibreRingRadialAngularFactor (ginibreClosedHeightReadout v (T y)) i).det) →
    (∀ i,‖z i‖≤1) →
    (∀ y,χ y≠0 → ∀ i,‖ginibreRingRadialShift z y i‖≤2) →
    (∀ y,χ y≠0 → ‖ginibreRingRadialReplacementPrefactor (W:ℝ) p z y‖≤B) →
    Integrable f N₀ →
    ginibreSchurHaarTranslatedDividedValue e i₀ z r χ =
      ((crossoverBulkUnnormalizedOrbitalPrefactor k l p q*c.toReal:ℝ):ℂ)*(∫ x,f x ∂N₀) := by
  intro W q z χ μ H T P η N₀ f hOn hMap hPhase hUnit hz hShift hPref hInt
  let α := (ginibreFrameNormalizedTrueTangentMeasure k l W q).restrict (ginibreTangentGramIncrementChart k l r)
  let P₀ := (α.prod μ).prod (H.prod ν)
  let m₀ := ginibreFrameTrueTangentMeasure k l W q univ
  let read := crossoverBulkHeatProductReadout (k:=k) (l:=l)
  have hWide : (W:ℝ)≠(k+1:ℕ) := by exact_mod_cast (show W≠k+1 by unfold W; omega)
  have hPush : m₀ • P₀.map read=N₀ :=
    map_crossoverBulkFullWishartHeatGramReference hδ hδ₁ (sq_nonneg ‖a‖) hBulk W
      (by unfold W; positivity) ε r ν hK h₀ h₁ hIn
  have hRead : Measurable read :=
    (measurable_fst.comp measurable_snd).prodMk ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_snd).prodMk
        ((ginibreFrameQuadraticReadoutEquiv (k+1) l).measurable.comp (measurable_fst.comp measurable_fst))))
  have hf : Measurable f := (Complex.continuous_exp.measurable.comp
    ((measurable_crossoverBulkCanonicalHeatExponent Z hZ a u (W:ℝ)).const_mul _)).mul
      (measurable_crossoverBulkCanonicalHeatDeterminant Z hZ a u (W:ℝ))
  have hInt₀ : Integrable f (P₀.map read) := by
    have h := hPush.symm ▸ hInt
    exact (integrable_smul_measure h₀ h₁).mp h
  have hAE : crossoverBulkPhysicalHeatSchurMark Z a u W=ᵐ[P₀] f ∘ read := by
    have hUnit₀ := (Measure.quasiMeasurePreserving_snd (μ:=H) (ν:=ν)).ae hUnit
    have hUnit₁ := (Measure.quasiMeasurePreserving_snd (μ:=α.prod μ) (ν:=H.prod ν)).ae hUnit₀
    filter_upwards [hUnit₁] with x hx
    exact crossoverBulkPhysicalHeatSchurMark_eq_rescale Z a u hu W hWide x (hx x.2.1)
  have hI : Integrable (crossoverBulkPhysicalHeatSchurMark Z a u W) P₀ :=
    ((integrable_map_measure hf.aestronglyMeasurable hRead.aemeasurable).mp hInt₀).congr hAE.symm
  have hIntegral : (∫ x,f x ∂N₀)=m₀.toReal • ∫ x,crossoverBulkPhysicalHeatSchurMark Z a u W x ∂P₀ := by
    rw [← hPush,integral_smul_measure,integral_map hRead.aemeasurable hf.aestronglyMeasurable]
    exact congrArg (fun y : ℂ ↦ m₀.toReal • y) (integral_congr_ae hAE.symm)
  have hFinite := ginibreHaarTranslatedDividedValue_eq_fullWishartHeat e i₀ hL a u hδ hδ₁ hBulk hW r A hA Z hZ
    ν D hD hOff h₀ h₁ hc₀ hc₁ hB hOn hMap hPhase hz hShift hPref hI
  change ginibreSchurHaarTranslatedDividedValue e i₀ z r χ=
    ((crossoverBulkUnnormalizedOrbitalPrefactor k l p q*m₀.toReal*c.toReal:ℝ):ℂ)*
      (∫ x,crossoverBulkPhysicalHeatSchurMark Z a u W x ∂P₀) at hFinite
  rw [hFinite,hIntegral,Complex.real_smul]
  simp only [Complex.ofReal_mul]
  ring

end NHBandPoisson
