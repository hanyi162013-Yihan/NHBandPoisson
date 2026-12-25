module

public import NHBandPoisson.CrossoverArcCompanionReferenceIntegral
public import NHBandPoisson.CrossoverRankOneRegularLikelihoodLaw

/-! At zero background the ordinary finite radial correction cancels
exactly and its mean is one for every nonvanishing angular factor.
The Gaussian sector likelihood then involves only the previously
identified joint scalar score and determinant ratio. -/

@[expose] public noncomputable section

open Set MeasureTheory

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "Ω" => (J→ℝ) × (J→ℝ)

theorem crossoverRankOneRadialMoment_center_eq (k : ℕ) {T : ℂ} (hT : T≠0) :
    crossoverRankOneRadialMoment k 0 (k+1) 0 T =
      crossoverRankOneRadialCommonFactor k 0*Complex.exp (crossoverRankOneAngularLogWeight (k+1) 0 T) := by
  have hz : crossoverTruncatedExp k 0=1 := by
    unfold crossoverTruncatedExp
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ h
      simp [zero_pow h]
    · simp
  rw [crossoverRankOneRadialMoment_zero_eq_truncatedExp k (by positivity) 0 T hT]
  simpa [hz] using crossoverRankOneRadialReference_eq_angularLogWeight k 0 T hT

theorem crossoverRankOneRadialCommonFactor_center_ne_zero (k : ℕ) :
    crossoverRankOneRadialCommonFactor k 0≠0 := by
  unfold crossoverRankOneRadialCommonFactor
  have hF : (k.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hW : ((k+1:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (by positivity)
  exact mul_ne_zero (mul_ne_zero hF (pow_ne_zero _ (inv_ne_zero hW))) (Complex.exp_ne_zero _)

theorem crossoverRankOneFiniteRegularMean_center (k : ℕ) (y : J→ℝ)
    (hy : ∀ i, crossoverRankOneAngularFactor (y ((finRotate (l+1)).symm i)) (y i)≠0) :
    crossoverRankOneFiniteRegularMean k 0 y=1 := by
  funext i
  unfold crossoverRankOneFiniteRegularMean
  simp only [map_zero,Complex.ofReal_zero,Pi.one_apply]
  rw [crossoverRankOneRadialMoment_one_eq k 0 _ (hy i)]
  simp only [zero_div,sub_zero,one_mul,zero_mul,add_zero]
  rw [crossoverRankOneRadialMoment_center_eq k (hy i)]
  exact div_self (mul_ne_zero (crossoverRankOneRadialCommonFactor_center_ne_zero k) (Complex.exp_ne_zero _))

theorem crossoverRankOneRegularRadialRatio_center (k : ℕ) (y : J→ℝ)
    (hy : ∀ i, crossoverRankOneAngularFactor (y ((finRotate (l+1)).symm i)) (y i)≠0) :
    crossoverRankOneRegularRadialRatio k 0 y=1 := by
  unfold crossoverRankOneRegularRadialRatio
  simp only [Complex.ofReal_zero]
  simp_rw [crossoverRankOneRadialMoment_center_eq k (hy _)]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Complex.exp_sum]
  exact div_self (mul_ne_zero (pow_ne_zero _ (crossoverRankOneRadialCommonFactor_center_ne_zero k))
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Complex.exp_ne_zero _))

theorem crossoverArcCenteredCompanionReferenceLikelihood_on_regular
    (k : ℕ) (m : ℤ) (x : Ω) {ρ : ℝ} (hρ : ρ≤1)
    (hx : x∈crossoverRankOneRegularChartReference ρ k 0 m) :
    crossoverArcCenteredCompanionReferenceLikelihood k m (crossoverRankOneFreeReferenceCoordinates 0 (k+1) x) =
      Complex.exp (crossoverRankOneScalarLogReference k 0 m x)*
        crossoverRankOneFiniteRegularDeterminantRatioReference k 0 m x := by
  let W := ((k+1:ℕ):ℝ)
  let b := crossoverRankOneScalarReference 0 W x.1
  let y (i : J) := crossoverRankOneScalarReference 0 W x.2 i+crossoverRankOneWindingMean (l+1) m
  let u := crossoverRankOneFreeReferenceCoordinates 0 W x
  have hb : crossoverRankOneFreeArray u.1=b := crossoverRankOneFreeArray_reference_eq 0 W x.1
  have hv := crossoverRankOneFreeArray_reference_eq (l:=l) 0 W x.2
  have hy : crossoverRankOneFreeAngularArray m u=y := by unfold crossoverRankOneFreeAngularArray y; rw [show crossoverRankOneFreeArray u.2=_ from hv]
  have hstep (i) : |b i|+|y i|≤ρ := by
    simpa only [b,y,W,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] using hx i
  have hT (i) : crossoverRankOneAngularFactor (y ((finRotate (l+1)).symm i)) (y i)≠0 := by
    intro hz
    have h := norm_crossoverRankOneAngularFactor_sub_one_le (y ((finRotate (l+1)).symm i)) (y i)
    rw [hz,zero_sub,norm_neg,norm_one] at h
    linarith only [h,hstep ((finRotate (l+1)).symm i),hstep i,abs_nonneg (b i),
      abs_nonneg (b ((finRotate (l+1)).symm i)),hρ]
  unfold crossoverArcCenteredCompanionReferenceLikelihood crossoverRankOneScalarLogReference
    crossoverRankOneFiniteRegularDeterminantRatioReference
  simp only [norm_zero,zero_pow (by decide : (2:ℕ)≠0),← Nat.cast_add_one]
  change Complex.exp ((crossoverRankOnePositiveScalarCorrection 0 W (crossoverRankOneFreeArray u.1):ℂ)+
    crossoverRankOneAngularScalarCorrection 0 W (crossoverRankOneFreeAngularArray m u))*
      ((crossoverRankOneRegularSiteEdge (crossoverRankOneFreeArray u.1) (crossoverRankOneFreeAngularArray m u) 1 0).det/
        (ginibreFlatAugmentedSiteEdge (l+1) 0).det)*crossoverRankOneRegularRadialRatio k 0 (crossoverRankOneFreeAngularArray m u) =
    Complex.exp ((crossoverRankOnePositiveScalarCorrection 0 W b:ℂ)+crossoverRankOneAngularScalarCorrection 0 W y)*
      ((crossoverRankOneRegularSiteEdge b y (crossoverRankOneFiniteRegularMean k 0 y) 0).det/
        (ginibreFlatAugmentedSiteEdge (l+1) 0).det)
  rw [hb,hy,crossoverRankOneRegularRadialRatio_center k y hT,crossoverRankOneFiniteRegularMean_center k y hT,mul_one]

end NHBandPoisson
