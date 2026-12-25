module

public import NHBandPoisson.CrossoverRankOneMixedReferencePolynomial
public import NHBandPoisson.CrossoverRankOnePhysicalMixedFree

/-! The finite Gaussian reference and the physical free coordinates
give the same mixed likelihood and determinant polynomial. -/

@[expose] public noncomputable section

open Polynomial

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "Ω" => (J→ℝ) × (J→ℝ)

theorem crossoverRankOneMixedFreeReferenceCoordinates_angular
    (k : ℕ) (a z : ℂ) (m : ℤ) (v : Ω) :
    crossoverRankOneFreeAngularArray m (crossoverRankOneMixedFreeReferenceCoordinates
      (‖a‖^2) (‖z‖^2) ((k+1:ℕ):ℝ) v)=
      crossoverRankOneMixedReferenceAngular k z m v := by
  unfold crossoverRankOneFreeAngularArray crossoverRankOneMixedReferenceAngular
  change (fun i ↦ crossoverRankOneFreeArray
      (fun j : Fin l ↦ crossoverRankOneScalarReference (‖z‖^2) ((k+1:ℕ):ℝ) v.2 j.castSucc) i+
        crossoverRankOneWindingMean (l+1) m)=_
  rw [crossoverRankOneFreeArray_reference_eq]

theorem crossoverRankOneMixedFreeReferenceCoordinates_mem_chart_iff
    (ρ : ℝ) (k : ℕ) (a z : ℂ) (m : ℤ) (v : Ω) :
    crossoverRankOneMixedFreeReferenceCoordinates (‖a‖^2) (‖z‖^2) ((k+1:ℕ):ℝ) v∈
      crossoverRankOneFreeRegularChart ρ m ↔ v∈crossoverRankOneMixedRegularChartReference ρ k a z m := by
  change (∀ i, |crossoverRankOneFreeArray (crossoverRankOneMixedReferenceFreePositive k a v) i|+
    |crossoverRankOneFreeAngularArray m (crossoverRankOneMixedFreeReferenceCoordinates
      (‖a‖^2) (‖z‖^2) ((k+1:ℕ):ℝ) v) i|≤ρ) ↔ _
  rw [crossoverRankOneFreeArray_mixedReferencePositive,crossoverRankOneMixedFreeReferenceCoordinates_angular]
  rfl

set_option maxHeartbeats 1600000 in
theorem crossoverRankOneMixedFreeSourcePolynomial_eq_reference
    (ρ : ℝ) (k : ℕ) (a z : ℂ) (m : ℤ) (v : Ω) :
    crossoverRankOneMixedFreeSourcePolynomial ρ k a z m
      (crossoverRankOneMixedFreeReferenceCoordinates (‖a‖^2) (‖z‖^2) ((k+1:ℕ):ℝ) v)=
    crossoverRankOneMixedReferencePolynomial ρ k a z m v := by
  let W := ((k+1:ℕ):ℝ)
  let F := crossoverRankOneMixedFreeReferenceCoordinates (‖a‖^2) (‖z‖^2) W v
  let b := crossoverRankOneMixedReferencePositive k a v
  let x := crossoverRankOneMixedReferenceFreePositive k a v
  let y := crossoverRankOneMixedReferenceAngular k z m v
  let D := crossoverRankOneRegularSiteEdge b y (crossoverRankOneFiniteRegularMean k z y) a
  let D₀ := ginibreFlatAugmentedSiteEdge (l+1) a
  let L := Complex.exp ((crossoverRankOnePositiveScalarCorrection (‖a‖^2) W b:ℂ)+
    crossoverRankOneAngularScalarCorrection (‖z‖^2) W y)
  have hb : crossoverRankOneFreeArray F.1=b := crossoverRankOneFreeArray_mixedReferencePositive k a v
  have hy : crossoverRankOneFreeAngularArray m F=y :=
    crossoverRankOneMixedFreeReferenceCoordinates_angular k a z m v
  have h := crossoverRankOneMixedFreeReferenceCoordinates_mem_chart_iff ρ k a z m v
  have he : (crossoverRankOneFreeRegularChart ρ m).indicator (fun _ ↦ L) F=
      crossoverRankOneMixedCutLikelihood ρ k a z m v := by
    by_cases hv : v∈crossoverRankOneMixedRegularChartReference ρ k a z m
    · rw [Set.indicator_of_mem (h.mpr hv),crossoverRankOneMixedCutLikelihood,Set.indicator_of_mem hv]
      rfl
    · rw [Set.indicator_of_notMem (fun hf ↦ hv (h.mp hf)),
        crossoverRankOneMixedCutLikelihood,Set.indicator_of_notMem hv]
  change crossoverRankOneMixedFreeSourcePolynomial ρ k a z m F=_
  unfold crossoverRankOneMixedFreeSourcePolynomial
  dsimp only
  rw [hb,hy]
  change Polynomial.C ((crossoverRankOneFreeRegularChart ρ m).indicator (fun _ ↦ L) F)*
      crossoverRankOneFlatSourcePolynomial x y (z-a) D₀.det D=_
  rw [he]
  rfl

end NHBandPoisson
