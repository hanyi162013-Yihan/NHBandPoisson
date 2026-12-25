module

public import NHBandPoisson.CrossoverRankOneSchurMassCoordinates
public import NHBandPoisson.GinibreFlatRadialMoment
public import NHBandPoisson.GinibreWishartTraceMoments
public import NHBandPoisson.SphericalShareParticipationConcentration
public import NHBandPoisson.PinnedGammaProfile

/-! The positive Haar block masses at rank one are normalized independent
Gamma variables. Integrating out their common scale gives pinned log coordinates. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "J" => Fin (l+1)
local notation "R" => Fin 1 ⊕ Fin m
local notation "F" => Fin 1
local notation "M" => Matrix F F ℂ
local notation "V" => Matrix R F ℂ

theorem normalizeCoordinateWeights_smul {n : ℕ} (s : ℝ) (hs : s ≠ 0) (x : Fin n → ℝ) :
    normalizeCoordinateWeights (s • x) = normalizeCoordinateWeights x := by
  funext i
  simp only [normalizeCoordinateWeights,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
  exact mul_div_mul_left _ _ hs

private def gaussianMasses (d : R ≃ Site (1+k) (l+1)) (X : V) : J → ℝ :=
  fun i ↦ (schurFlagRingBlockMass d X i).trace.re

private theorem measurePreserving_gaussianMasses (d : R ≃ Site (1+k) (l+1)) :
    MeasurePreserving (gaussianMasses d) (circularGaussianRowArrayLaw R F (1/2))
      (Measure.pi (fun _ : J ↦ gammaMeasure (k+1) 1)) := by
  let f (A : M) := A.trace.re
  have hf : Measurable f := (Complex.continuous_re.comp continuous_id.matrix_trace).measurable
  have hLaw : MeasurePreserving f (complexWishartLaw (1+k) 1) (gammaMeasure (k+1) 1) := by
    refine ⟨hf,?_⟩
    simpa only [ginibreScaledWishartLaw_one,Nat.cast_one,one_mul,Nat.cast_add,
        add_comm (1:ℝ)] using
      map_ginibreScaledWishartLaw_trace (k:=1) (r:=1+k) (by omega) (by omega) 1 zero_lt_one
  let : IsProbabilityMeasure (gammaMeasure (k+1) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) (by positivity)
  exact (measurePreserving_pi (fun _ : J ↦ complexWishartLaw (1+k) 1)
    (fun _ : J ↦ gammaMeasure (k+1) 1) (fun _ ↦ hLaw)).comp
      (measurePreserving_schurFlagGaussianBlockMasses d)

private theorem gaussianMasses_mul_right (d : R ≃ Site (1+k) (l+1)) (X : V) (T : M) :
    gaussianMasses d (X*T) = ‖T.det‖^2 • gaussianMasses d X := by
  funext i
  have hGram : schurFlagRingBlockMass d (X*T) i = Tᴴ*schurFlagRingBlockMass d X i*T := by
    simp only [schurFlagRingBlockMass,flagConstraintCovariance,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have hTrace (A : M) : A.trace=A.det := by simp [Matrix.trace]
  simpa only [gaussianMasses,hGram,hTrace,Pi.smul_apply,smul_eq_mul] using
    det_re_conjTranspose_mul_right T (schurFlagRingBlockMass d X i)

theorem measurable_crossoverRankOneSchurBlockMass (d : R ≃ Site (1+k) (l+1)) :
    Measurable (crossoverRankOneSchurBlockMass d) := by
  have hC : (fun u : ComplexUnitary R ↦ gaussianMasses d (schurFlagUnitaryColumns u)) =
      crossoverRankOneSchurBlockMass d := by
    funext u i
    simp [gaussianMasses,crossoverRankOneSchurBlockMass,Matrix.trace]
  rw [← hC]
  exact (measurePreserving_gaussianMasses d).measurable.comp
    (continuous_subtype_val.matrix_submatrix id Sum.inl).measurable

/-- Haar block masses have the normalized product Gamma law. -/
theorem lintegral_crossoverRankOneSchurBlockMass_eq_gamma (d : R ≃ Site (1+k) (l+1))
    {H : (J → ℝ) → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ u, H (crossoverRankOneSchurBlockMass d u) ∂complexUnitaryHaar R) =
      ∫⁻ x, H (normalizeCoordinateWeights x) ∂Measure.pi (fun _ : J ↦ gammaMeasure (k+1) 1) := by
  let H₁ := H ∘ normalizeCoordinateWeights (W:=l+1)
  have hH₁ : Measurable H₁ := hH.comp (measurable_normalizeCoordinateWeights _)
  let G := H₁ ∘ gaussianMasses d
  have hG : Measurable G := hH₁.comp (measurePreserving_gaussianMasses d).measurable
  have hInv (X : V) (T : M) (_ : T.IsUpperTriangular) (hT : T.det ≠ 0) : G (X*T)=G X := by
    unfold G H₁
    simp only [Function.comp_apply,gaussianMasses_mul_right]
    rw [normalizeCoordinateWeights_smul _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hT))]
  have hUnitary (u : ComplexUnitary R) : gaussianMasses d (schurFlagUnitaryColumns u) =
      crossoverRankOneSchurBlockMass d u := by
    funext i
    simp [gaussianMasses,crossoverRankOneSchurBlockMass,Matrix.trace]
  have hNorm (u : ComplexUnitary R) :
      normalizeCoordinateWeights (crossoverRankOneSchurBlockMass d u) = crossoverRankOneSchurBlockMass d u := by
    funext i
    unfold normalizeCoordinateWeights
    rw [sum_crossoverRankOneSchurBlockMass,div_one]
  calc
    _ = ∫⁻ u, G (schurFlagUnitaryColumns u) ∂complexUnitaryHaar R := by
      apply lintegral_congr
      intro u
      simp only [G,H₁,Function.comp_apply,hUnitary,hNorm]
    _ = ∫⁻ X, G X ∂circularGaussianRowArrayLaw R F (1/2) :=
      (lintegral_gaussianColumns_eq_haarFlag (by norm_num) G hG hInv).symm
    _ = _ := (measurePreserving_gaussianMasses d).lintegral_comp hH₁

theorem lintegral_crossoverRankOneSchurBlockMass_eq_pinned (d : R ≃ Site (1+k) (l+1))
    {H : (J → ℝ) → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ u, H (crossoverRankOneSchurBlockMass d u) ∂complexUnitaryHaar R) =
      ∫⁻ x, pinnedGammaProfileDensity k l x * H (normalizeCoordinateWeights (pinnedProfileMass x)) := by
  rw [lintegral_crossoverRankOneSchurBlockMass_eq_gamma d hH]
  exact lintegral_pinnedGammaProfile k l (hH.comp (measurable_normalizeCoordinateWeights _))
    (fun s hs x _ ↦ congrArg H (normalizeCoordinateWeights_smul s hs.ne' x))

end NHBandPoisson
