module

public import NHBandPoisson.CrossoverBulkContourComparison
public import NHBandPoisson.CrossoverBulkContourMeasurability
public import NHBandPoisson.CrossoverBulkFinitePolarFubini
public import NHBandPoisson.CrossoverBulkTranslatedSchurCoarea

/-! The signed fixed-frame integral gives both the original Schur
coarea and the retained rectangular Wishart coarea. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "Y" => J→ComplexUnitary F
local notation "T" => FlagLowerEntry (k+1)→ℂ
local notation "P" => Fin l→HermitianMatrixCoordinates (k+1)
local notation "X" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)

def crossoverBulkHaarOriginalRadialMark (n : ℕ) (z : F→ℂ) (y : P) (t : T) (Y₀ : Y) : ℂ :=
  let x := crossoverSourcePositiveHaarChartBack y
  let B := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
  ∫ R : J→M,ginibreRingRedistributedIntegrand z (schurFlagUpperOfSpectral z t)
    (ginibreGramBlockAmplitude B) (ginibreGramBlockComplement B) R Y₀ n
      ∂Measure.pi (fun _ ↦ ginibreScaledWishartLaw (k+1+n:ℕ) (k+1) (k+1))

theorem measurable_crossoverBulkHaarOriginalRadialMark (n : ℕ) (z : F→ℂ) :
    Measurable (fun x : P×(T×Y) ↦ crossoverBulkHaarOriginalRadialMark n z x.1 x.2.1 x.2.2) := by
  let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (k+1+n:ℕ) (k+1) (k+1))
  let X₀ := (P×(T×Y))×(J→M)
  let R (x : X₀) := crossoverSourcePositiveHaarChartBack x.1.1
  let B (x : X₀) := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout (R x)))
  let A (x : X₀) := schurFlagUpperOfSpectral z x.1.2.1
  have hR : Measurable R := measurable_crossoverSourcePositiveHaarChartBack.comp (measurable_fst.comp measurable_fst)
  have hAnchor : Measurable (anchoredConeField (k:=k+1) (n:=l)) := by
    apply measurable_pi_iff.mpr
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact measurable_const
    · exact (continuous_hermitianMatrixOfCoordinates (k+1)).measurable.comp (measurable_pi_apply j)
  have hB : Measurable B := measurable_ginibreNormalizeSchurMassField.comp
    (hAnchor.comp (measurable_ginibreFrameClosedAnchoredReadout.comp hR))
  have hA : Measurable A := continuous_schurFlagUpperOfSpectral.measurable.comp
    (measurable_const.prodMk (measurable_fst.comp (measurable_snd.comp measurable_fst)))
  let _ : IsProbabilityMeasure (ginibreScaledWishartLaw ((k+1+n:ℕ):ℝ) (k+1) (k+1)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_smul _).aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  have h := measurable_ginibreRingRedistributedIntegrand_of_measurable z hA
    (measurable_ginibreGramBlockAmplitude.comp hB) (measurable_ginibreGramBlockComplement.comp hB)
    measurable_snd (measurable_snd.comp (measurable_snd.comp measurable_fst)) n
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable

theorem ginibreSchurGramSoftRetainedMoment_all_eq_HaarOriginalRadialMark
    (n : ℕ) (z : F→ℂ) (y : P) (t : T) :
    let x := crossoverSourcePositiveHaarChartBack y
    let B := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
    ginibreSchurGramSoftRetainedMoment z 0 ∅ n (fun _ : Y ↦ 1) B t =
      ∫ Y₀ : Y,crossoverBulkHaarOriginalRadialMark n z y t Y₀
        ∂Measure.pi (fun _ : J ↦ complexUnitaryHaar F) := by
  intro x B
  unfold ginibreSchurGramSoftRetainedMoment
  have hUniv : ginibreRadialRetainedField (l:=l) (k:=k) 0 (∅ : Set M)=univ := by
    ext r
    simp [ginibreRadialRetainedField]
  simp only [hUniv,Measure.restrict_univ,Complex.ofReal_one,one_mul]
  let w : ℝ≥0 := (k+1+n:ℕ)
  have hW : 0<w := by unfold w; positivity
  let _ : IsProbabilityMeasure (ginibreScaledWishartLaw ((k+1+n:ℕ):ℝ) (k+1) (k+1)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_smul _).aemeasurable).mpr inferInstance
  have h := integrable_ginibreRingRedistributedIntegrand_fixedFrame (l:=l) (k:=k)
    w hW n z (schurFlagUpperOfSpectral z t) (ginibreGramBlockAmplitude B) (ginibreGramBlockComplement B)
  exact integral_prod_symm _ (by simpa only [w,NNReal.coe_natCast] using h)

theorem crossoverBulkUpperOfOffset (a : ℂ) {ε : ℝ} (hε : ε≠0) (d : F→ℂ) (t : T) :
    a • (1:M)+(ε:ℂ) • ((ε:ℂ)⁻¹ • schurFlagUpperOfSpectral (fun i ↦ (ε:ℂ)*d i) t) =
      schurFlagUpperOfSpectral (fun i ↦ a+(ε:ℂ)*d i) t := by
  rw [smul_smul,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hε),one_smul]
  ext i j
  by_cases h : i=j
  · subst j
    simp [schurFlagUpperOfSpectral,add_assoc]
  · simp [schurFlagUpperOfSpectral,h]

set_option maxHeartbeats 3500000 in
theorem crossoverBulkHaarOriginalRadialMark_eq_contourSum (hL : 3≤l+1)
    (n : ℕ) (a : ℂ) (ε : ℝ) (hε : ε≠0) (d : F→ℂ)
    (y : P) (t : T) (Y₀ : Y) (g : Finset J)
    (hg : ∀ i∈g,IsUnit (ginibreRingAngularLower Y₀ i).det)
    {e : ℝ} (he : 0≤e) (hz : ∀ i,‖a+(ε:ℂ)*d i‖≤e) :
    let z (i : F) := a+(ε:ℂ)*d i
    crossoverBulkHaarOriginalRadialMark n z y t Y₀ =
      ∑ R₀∈g.powerset,crossoverBulkHaarPhysicalContourMark n a ε d g R₀ y t Y₀ := by
  intro z
  let x := crossoverSourcePositiveHaarChartBack y
  let Q := crossoverSpatialPhysicalAmplitudeFrame x
  let U := crossoverSpatialPhysicalComplement x
  let A := schurFlagUpperOfSpectral z t
  have hEq := crossoverBulkUpperOfOffset a hε d t
  let w : ℝ≥0 := (k+1+n:ℕ)
  let f (R : J→M) := ginibreRingSpatialSpecialRadialFactor z (fun _ ↦ A) 0 ε Q U R Y₀
  calc
    _ = ∫ R : J→M,f R*∏ i,(ginibreRingOrdinaryRedistributedFactor z R Y₀ i)^n
          ∂Measure.pi (fun _ ↦ ginibreScaledWishartLaw (w:ℝ) (k+1) (k+1)) := by
      unfold crossoverBulkHaarOriginalRadialMark
      refine integral_congr_ae (ae_of_all _ fun R ↦ ?_)
      have hF := ginibreRingRedistributedIntegrand_canonicalGram_eq_physical x z A R Y₀ n
      simpa only [f,ginibreRingSpatialSpecialRadialFactor_const_zero] using hF
    _ = ∑ R₀∈g.powerset,crossoverBulkMixedContourSector (w:ℝ) n z Y₀ g R₀ f :=
      integral_crossoverBulkSpatialRadial_eq_contourSector_sum hL w (by unfold w; positivity)
        n z (fun _ ↦ A) 0 ε Q U Y₀ he hz g hg
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      unfold crossoverBulkHaarPhysicalContourMark
      dsimp only
      rw [hEq]
      rfl

set_option maxHeartbeats 4400000 in
theorem ginibreSchurGramTranslatedMoment_eq_HaarPhysicalContourMark
    (n : ℕ) (a : ℂ) (ε : ℝ) (hε : ε≠0) (d : F→ℂ) (y : P) (t : T) (χ : Y→ℝ) :
    let z (i : F) := a+(ε:ℂ)*d i
    let x := crossoverSourcePositiveHaarChartBack y
    let B := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
    ginibreSchurGramTranslatedMoment z n χ B t =
      ∫ Y₀ : Y,(χ Y₀:ℂ)*crossoverBulkHaarPhysicalContourMark n a ε d Finset.univ ∅ y t Y₀
        ∂Measure.pi (fun _ : J ↦ complexUnitaryHaar F) := by
  intro z x B
  unfold ginibreSchurGramTranslatedMoment ginibreSchurGramTranslatedMomentOfMeasure
  refine integral_congr_ae (ae_of_all _ fun Y₀ ↦ ?_)
  apply congrArg ((χ Y₀:ℂ)*·)
  unfold crossoverBulkHaarPhysicalContourMark
  rw [crossoverBulkMixedContourSector_univ_empty]
  refine congrArg (_*·) (integral_congr_ae (ae_of_all _ fun R ↦ ?_))
  have hEq := crossoverBulkUpperOfOffset a hε d t
  rw [hEq]
  have hF := ginibreRingRedistributedIntegrand_canonicalGram_eq_physical x z (schurFlagUpperOfSpectral z t)
    (fun i ↦ R i-ginibreRingRadialShift z Y₀ i) Y₀ 0
  simp only [ginibreRingRedistributedIntegrand,ginibreFormalFactoredDeterminant,pow_zero,
    Finset.prod_const_one,mul_one,ginibreRingSpatialSpecialRadialFactor_const_zero] at hF
  rw [ginibreRingSpatialSpecialRadialFactor_const_zero]
  exact hF

end NHBandPoisson
