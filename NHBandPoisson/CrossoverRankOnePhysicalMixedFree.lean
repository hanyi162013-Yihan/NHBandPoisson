module

public import NHBandPoisson.CrossoverRankOneMixedFlatGrade
public import NHBandPoisson.CrossoverRankOnePhysicalFreeIntegral

/-! After averaging the regular radials, the physical mixed determinant
has the two-energy quadratic density times its flat source polynomial. -/

@[expose] public noncomputable section

open Matrix Polynomial Set
open scoped BigOperators

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "V" => (Fin l→ℝ) × (Fin l→ℝ)
local notation "X₀" => Fin 1 × Fin 1
local notation "K" => X₀ × Fin l
local notation "F" => K ⊕ X₀

def crossoverRankOneMixedFreeSourcePolynomial (ρ : ℝ) (k : ℕ) (a z : ℂ)
    (m : ℤ) (v : V) : ℂ[X] :=
  let W := ((k+1:ℕ):ℝ)
  let b := crossoverRankOneFreeArray v.1
  let y := crossoverRankOneFreeAngularArray m v
  let D := crossoverRankOneRegularSiteEdge b y (crossoverRankOneFiniteRegularMean k z y) a
  let D₀ := ginibreFlatAugmentedSiteEdge (l+1) a
  let L := (crossoverRankOneFreeRegularChart ρ m).indicator
    (fun _ : V ↦ Complex.exp ((crossoverRankOnePositiveScalarCorrection (‖a‖^2) W b:ℂ)+
      crossoverRankOneAngularScalarCorrection (‖z‖^2) W y)) v
  Polynomial.C L*crossoverRankOneFlatSourcePolynomial v.1 y (z-a) D₀.det D

def crossoverRankOnePhysicalMixedFreeDeterminant (ρ : ℝ) (k : ℕ) (a z : ℂ)
    (m : ℤ) (Q : Matrix F K ℂ) (v : V) : ℂ :=
  let b := crossoverRankOneFreeArray v.1
  let y := crossoverRankOneFreeAngularArray m v
  (crossoverRankOneFreeRegularChart ρ m).indicator (fun _ : V ↦
    (Real.exp (-((k+1:ℕ):ℝ)*periodicEnergy (‖a‖^2) b):ℂ)*
      crossoverRankOneOrdinaryRadialProduct k (‖z‖^2) y*
      crossoverRankOneMixedSiteDeterminant b y a z Q
        (crossoverRankOneFiniteRegularMean k z y)) v

set_option maxHeartbeats 2600000 in
theorem crossoverRankOnePhysicalMixedFreeDeterminant_eq_weightedPolynomial
    {δ : ℝ} (hδ : 0<δ) (ρ : ℝ) (k : ℕ) (a z : ℂ) (ha : δ≤1-‖a‖^2)
    (m : ℤ) (v : V) (Q : Matrix F K ℂ)
    (hQ : Matrix.fromCols Q (ginibreCycleFrameAdjoint l
      (crossoverRankOnePhysicalFrame (crossoverRankOneFreeArray v.1))*
        ginibreCycleNormalColumns l)∈Matrix.unitaryGroup F ℂ) :
    let q := ‖a‖^2
    let q' := ‖z‖^2
    let W := ((k+1:ℕ):ℝ)
    let D₀ := ginibreFlatAugmentedSiteEdge (l+1) a
    let S := ((l+1:ℕ):ℂ)^2*D₀.det*crossoverNormalBorderSign (K⊕K) (X₀⊕X₀)
    let e := (Real.exp (-W*(quadraticRingEnergy q (crossoverRankOneFreeArray v.1)+
      quadraticRingEnergy q' (crossoverRankOneFreeArray v.2))):ℂ)
    let γ := crossoverRankOneRadialCommonFactor k q'^(l+1)
    let w := (crossoverRankOneReferenceWindingWeight q' W (l+1) m:ℂ)
    let R := crossoverRankOneRegularRadialRatio k q' (crossoverRankOneFreeAngularArray m v)
    crossoverRankOnePhysicalMixedFreeDeterminant ρ k a z m Q v=
      S*(γ*w*e)*(crossoverRankOneMixedFreeSourcePolynomial ρ k a z m v).eval 1*R := by
  intro q q' W D₀ S e γ w R
  let b := crossoverRankOneFreeArray v.1
  let y₀ := crossoverRankOneFreeArray v.2
  let y := crossoverRankOneFreeAngularArray m v
  let M := crossoverRankOneFiniteRegularMean k z y
  let D := crossoverRankOneRegularSiteEdge b y M a
  let L := Complex.exp ((crossoverRankOnePositiveScalarCorrection q W b:ℂ)+
    crossoverRankOneAngularScalarCorrection q' W y)
  let P := crossoverRankOneFlatSourcePolynomial v.1 y (z-a) D₀.det D
  have hy : (∑ i,y i)=2*Real.pi*(m:ℝ) := by
    unfold y crossoverRankOneFreeAngularArray
    rw [Finset.sum_add_distrib,sum_crossoverRankOneFreeArray,zero_add,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,crossoverRankOneWindingMean_mul_length]
  have hD₀ : IsUnit D₀.det :=
    (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l a hδ ha).1
  have hBorder := crossoverRankOneMixedSiteDeterminant_eq_canonicalSourcePolynomial
    v.1 y m hy Q hQ M a z
  change crossoverRankOneMixedSiteDeterminant b y a z Q M=_ at hBorder
  have hP : crossoverRankOneMixedSiteDeterminant b y a z Q M=S*P.eval 1 := by
    rw [hBorder]
    unfold S P crossoverRankOneFlatSourcePolynomial
    rw [Polynomial.eval_mul,Polynomial.eval_C]
    unfold D b crossoverRankOneFreeArray
    field_simp [hD₀.ne_zero] <;> ring
  have hWind : w*e=Complex.exp ((-W*(quadraticRingEnergy q b+quadraticRingEnergy q' y):ℝ):ℂ) := by
    rw [← Complex.ofReal_mul,← Complex.ofReal_exp]
    exact congrArg Complex.ofReal
      (crossoverRankOneWindingWeight_mul_mixedQuadraticFree_eq q q' W m b y₀
        (sum_crossoverRankOneFreeArray v.2))
  have hCast : (k+1:ℝ)=W := by unfold W; norm_cast
  have hRad : γ*(w*e)*L*R=
      (Real.exp (-W*periodicEnergy q b):ℂ)*crossoverRankOneOrdinaryRadialProduct k q' y := by
    rw [hWind]
    have h := crossoverRankOneMixedScalarLikelihood_mul_gaussian_eq_radials k q q' b y
    dsimp only at h
    rw [hCast] at h
    exact h
  let B (_ : V) := (Real.exp (-W*periodicEnergy q b):ℂ)*
    crossoverRankOneOrdinaryRadialProduct k q' y*crossoverRankOneMixedSiteDeterminant b y a z Q M
  let H : Set V := crossoverRankOneFreeRegularChart ρ m
  change H.indicator B v=
    S*(γ*w*e)*(Polynomial.C (H.indicator (fun _ : V ↦ L) v)*P).eval 1*R
  by_cases hv : v∈H
  · rw [indicator_of_mem hv,indicator_of_mem hv,Polynomial.eval_mul,Polynomial.eval_C]
    change (Real.exp (-W*periodicEnergy q b):ℂ)*crossoverRankOneOrdinaryRadialProduct k q' y*
      crossoverRankOneMixedSiteDeterminant b y a z Q M=S*(γ*w*e)*(L*P.eval 1)*R
    rw [hP,← hRad]
    ring
  · rw [indicator_of_notMem hv,indicator_of_notMem hv]
    simp

end NHBandPoisson
