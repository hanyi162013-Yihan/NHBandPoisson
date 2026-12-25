module

public import NHBandPoisson.GinibreRankOneFullHaarPalm

/-! The original right eigenpair counting measure disintegrates, on
every positive-density bulk set, into the physical Haar Palm law. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem lintegral_ginibreRankOneHaarMassMeasure_eq_Palm
    (l n : ℕ) (a : ℂ) (ha : 0<crossoverRankOneSpectralDensity l n a)
    (f : (Fin (l+1)→ℝ)→ℝ≥0∞) :
    let d := crossoverRankOneRingLayout l n
    let q := schurFlagRingPivots d (by omega : 1≤1+n)
    let c := ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+(crossoverRankOneRingSize l n-1)) 1)
    c*(∫⁻ x,f x ∂ginibreRankOneHaarMassMeasure d q a)=
      ENNReal.ofReal (crossoverRankOneSpectralDensity l n a)*(∫⁻ x,f x ∂ginibreRankOneHaarMassPalm d q a) := by
  intro d q c
  let μ := ginibreRankOneHaarMassMeasure d q a
  let Z := μ univ
  have h := congrArg ENNReal.toReal (schurFlagHaarPhysicalDensity_rankOne_eq_lintegral d q a)
  rw [← crossoverRankOneHaarLatticeProfileMeasure_univ,← ginibreRankOneHaarMassMeasure_univ] at h
  have hEq : crossoverRankOneSpectralDensity l n a=(c*Z).toReal := h
  have hc : c≠⊤ := ENNReal.ofReal_ne_top
  have hZ₀ : Z≠0 := by
    intro he
    rw [he,mul_zero,ENNReal.toReal_zero] at hEq
    exact ha.ne' hEq
  have hZ₁ : Z≠⊤ := by
    intro he
    rw [he,ENNReal.mul_top (by unfold c schurFlagReferenceVolumeFactor; positivity : c≠0),
      ENNReal.toReal_top] at hEq
    exact ha.ne' hEq
  rw [hEq,ENNReal.ofReal_toReal (ENNReal.mul_ne_top hc hZ₁)]
  change _=(c*Z)*(∫⁻ x,f x ∂Z⁻¹ • μ)
  rw [lintegral_smul_measure,smul_eq_mul,← mul_assoc (c*Z),mul_assoc c Z,Z.mul_inv_cancel hZ₀ hZ₁,mul_one]

set_option maxHeartbeats 6400000 in
theorem lintegral_ginibreOriginalRightCount_on_eq_HaarPalm (l n : ℕ) (B : Set ℂ) (hB : MeasurableSet B)
    (hPos : ∀ a∈B,0<crossoverRankOneSpectralDensity l n a)
    (f : EigenpairMark (1+n) (l+1)→ℝ≥0∞) (hf : Measurable f) :
    let d := crossoverRankOneRingLayout l n
    let q := schurFlagRingPivots d (by omega : 1≤1+n)
    (∫⁻ p,B.indicator (fun _ ↦ f p) p.1 ∂rightEigenpairCountingMeasure (1+n) (l+1))=
      ∫⁻ a in B,ENNReal.ofReal (crossoverRankOneSpectralDensity l n a)*
        (∫⁻ p,f p ∂ginibreRankOneFullHaarPalm d q a) := by
  intro d q
  let E := EigenpairMark (1+n) (l+1)
  let κ := Measure.pi (fun _ : Fin (l+1) ↦ kernelSphereLaw (Fin (1+n)))
  let T := @ginibreEigenlineFromBlockDirections (1+n) (l+1)
  let F (p : E) := B.indicator (fun _ ↦ f p) p.1
  let g (a : ℂ) (x : Fin (l+1)→ℝ) := ∫⁻ u,f (T ((a,x),u)) ∂κ
  let c := ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+(crossoverRankOneRingSize l n-1)) 1)
  have hF : Measurable F := hf.indicator (measurable_fst hB)
  have h := lintegral_ginibreOriginalRightCount_eq_HaarMassMeasure (l:=l) (n:=n) F hF
  dsimp only at h
  change (∫⁻ p,F p ∂rightEigenpairCountingMeasure (1+n) (l+1))=_
  rw [h]
  have hTest (a : ℂ) :
      (∫⁻ x,∫⁻ u,F (T ((a,x),u)) ∂κ ∂ginibreRankOneHaarMassMeasure d q a)=
      B.indicator (fun a ↦ ∫⁻ x,g a x ∂ginibreRankOneHaarMassMeasure d q a) a := by
    by_cases ha : a∈B
    · simp only [F,T,ginibreEigenlineFromBlockDirections,indicator_of_mem ha,g]
    · simp only [F,T,ginibreEigenlineFromBlockDirections,indicator_of_notMem ha,lintegral_zero]
  change c*(∫⁻ a : ℂ,∫⁻ x,∫⁻ u,F (T ((a,x),u)) ∂κ ∂ginibreRankOneHaarMassMeasure d q a)=_
  simp_rw [hTest]
  rw [lintegral_indicator hB,← lintegral_const_mul' _ _ (show c≠⊤ from ENNReal.ofReal_ne_top)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hB] with a ha
  rw [lintegral_ginibreRankOneFullHaarPalm d q a f hf]
  exact lintegral_ginibreRankOneHaarMassMeasure_eq_Palm l n a (hPos a ha) (g a)

end NHBandPoisson
