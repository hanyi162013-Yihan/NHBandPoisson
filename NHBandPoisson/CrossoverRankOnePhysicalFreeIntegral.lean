module

public import NHBandPoisson.CrossoverRankOnePhysicalFreeRegularTest

/-! In free increment coordinates, the normalized regular chart
integral is exactly the Gaussian reference integral with its winding weight. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "Ω" => (J → ℝ) × (J → ℝ)
local notation "V" => (Fin l → ℝ) × (Fin l → ℝ)
local notation "P" => C(unitInterval,ℝ)

theorem crossoverRankOneRadialCommonFactor_eq_gamma (k : ℕ) (q : ℝ) :
    crossoverRankOneRadialCommonFactor k q=(crossoverRadialGammaConstant k (k+1:ℝ) q:ℂ) := by
  unfold crossoverRankOneRadialCommonFactor crossoverRadialGammaConstant
  push_cast
  rw [div_eq_mul_inv,inv_pow]

set_option maxHeartbeats 2300000 in
theorem crossoverRankOnePhysicalFreeRegularTest_eq_weightedReference
    (ρ : ℝ) (k : ℕ) (a : ℂ) (ha : ‖a‖^2<1) (m : ℤ) (g : P → ℂ) (x : V)
    (hD : x∈crossoverRankOneFreeRegularChart (l:=l) ρ m →
      IsUnit (crossoverRankOneRegularSiteEdge (crossoverRankOneFreeArray x.1) (crossoverRankOneFreeAngularArray m x)
        (crossoverRankOneFiniteRegularMean k a (crossoverRankOneFreeAngularArray m x)) a).det) :
    let q := ‖a‖^2
    let W := ((k+1:ℕ):ℝ)
    let d := Real.exp (-W*(quadraticRingEnergy q (crossoverRankOneFreeArray x.1)+
      quadraticRingEnergy q (crossoverRankOneFreeArray x.2)))
    let c := (ginibreTangentFourierDeterminant l q:ℂ)*(crossoverRankOneRadialCommonFactor k q)^(l+1)
    c*((crossoverRankOneReferenceWindingWeight q W (l+1) m:ℂ)*
      ((d:ℂ)*crossoverRankOneFreeRegularReferenceTest ρ k a m g x)) =
      crossoverRankOnePhysicalFreeRegularTest ρ k a m g x := by
  intro q W d c
  let b := crossoverRankOneFreeArray x.1
  let v := crossoverRankOneFreeArray x.2
  let y := crossoverRankOneFreeAngularArray m x
  let D := crossoverRankOneRegularSiteEdge b y (crossoverRankOneFiniteRegularMean k a y) a
  let j := (crossoverRankOnePhysicalReciprocalJacobian b:ℂ)
  let L := ((l+1:ℕ):ℂ)
  let γ := crossoverRankOneRadialCommonFactor k q^(l+1)
  let Δ := (ginibreTangentFourierDeterminant l q:ℂ)
  let r := D.det/(ginibreFlatAugmentedSiteEdge (l+1) a).det
  let N := crossoverRankOnePhysicalNormalFactor a b y D
  let Z := Complex.exp ((-W*(quadraticRingEnergy q b+quadraticRingEnergy q y):ℝ):ℂ)
  let E := Complex.exp ((crossoverRankOnePositiveScalarCorrection q W b:ℂ)+
    crossoverRankOneAngularScalarCorrection q W y)
  let R := crossoverRankOneRegularRadialRatio k q y
  let M := crossoverRankOneOrdinaryRadialProduct k q y
  let Q := (Real.exp (-W*periodicEnergy q b):ℂ)
  let f := g (unitIntervalNormalizedExponentialPath 1 (crossoverRankOneFreeLogPath x.1))
  let border := (crossoverRankOneCanonicalBorder b y D).det
  have hCast : (k+1:ℝ)=W := by unfold W; norm_cast
  by_cases hx : x∈crossoverRankOneFreeRegularChart (l:=l) ρ m
  · have hWind : (crossoverRankOneReferenceWindingWeight q W (l+1) m:ℂ)*(d:ℂ)=Z := by
      unfold Z
      rw [← Complex.ofReal_mul,← Complex.ofReal_exp]
      exact congrArg Complex.ofReal
        (crossoverRankOneWindingWeight_mul_quadraticFree_eq q W m b v (sum_crossoverRankOneFreeArray x.2))
    have hRad : γ*Z*E*R=Q*M := by
      have h := crossoverRankOneScalarLikelihood_mul_gaussian_eq_radials k q b y
      dsimp only at h
      rw [hCast] at h
      exact h
    have hB : L^2*j*border=Δ*r*N := crossoverRankOneCanonicalBorder_det a ha b y D (hD hx)
    unfold crossoverRankOneFreeRegularReferenceTest crossoverRankOnePhysicalFreeRegularTest
    rw [indicator_of_mem hx,indicator_of_mem hx,hCast]
    change (Δ*γ)*((crossoverRankOneReferenceWindingWeight q W (l+1) m:ℂ)*
      ((d:ℂ)*(E*r*N*f*R)))=Q*M*(L^2*j*border)*f
    rw [← mul_assoc _ (d:ℂ),hWind, hB]
    calc
      _ = (γ*Z*E*R)*(Δ*r*N)*f := by ring
      _ = _ := by rw [hRad]
  · unfold crossoverRankOneFreeRegularReferenceTest crossoverRankOnePhysicalFreeRegularTest
    rw [indicator_of_notMem hx,indicator_of_notMem hx,mul_zero,mul_zero,mul_zero]

set_option maxHeartbeats 2400000 in
theorem integral_crossoverRankOnePhysicalFreeRegularTest
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hL : 3≤l+1)
    (ρ : ℝ) (k : ℕ) (a : ℂ) (ha : δ≤1-‖a‖^2) (m : ℤ) (g : P → ℂ) (hg : Measurable g)
    (hD : ∀ x∈crossoverRankOneFreeRegularChart (l:=l) ρ m,
      IsUnit (crossoverRankOneRegularSiteEdge (crossoverRankOneFreeArray x.1) (crossoverRankOneFreeAngularArray m x)
        (crossoverRankOneFiniteRegularMean k a (crossoverRankOneFreeAngularArray m x)) a).det) :
    let q := ‖a‖^2
    let W := ((k+1:ℕ):ℝ)
    let Z := ginibreScalarTangentPartition l q W
    let ν := ((crossoverRankOneInnovationLaw l).prod (crossoverRankOneInnovationLaw l)).toMeasure
    let μ := (volume : Measure (Fin l → ℝ)).prod volume
    let C := (ginibreTangentFourierDeterminant l q:ℂ)*(crossoverRankOneRadialCommonFactor k q)^(l+1)*
      (Z.toReal:ℂ)^2
    C*((crossoverRankOneReferenceWindingWeight q W (l+1) m:ℂ)*
      (∫ x : Ω,
        crossoverRankOneCutRegularTest ρ k a m (fun p ↦ g (unitIntervalNormalizedExponentialPath 1 p.1)) x*
        crossoverRankOneReferenceRadialRatio k a m x ∂ν)) =
      ∫ x : V, crossoverRankOnePhysicalFreeRegularTest ρ k a m g x ∂μ := by
  intro q W Z ν μ C
  let F := crossoverRankOneFreeRegularReferenceTest (l:=l) ρ k a m g
  let E (x : V) := Real.exp (-W*(quadraticRingEnergy q (crossoverRankOneFreeArray x.1)+
    quadraticRingEnergy q (crossoverRankOneFreeArray x.2)))
  let c₀ := (ginibreTangentFourierDeterminant l q:ℂ)*(crossoverRankOneRadialCommonFactor k q)^(l+1)
  let w := (crossoverRankOneReferenceWindingWeight q W (l+1) m:ℂ)
  have hW : 0<W := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hq : q≤1-δ := by unfold q; linarith only [ha]
  have ha' : ‖a‖^2<1 := by linarith only [ha,hδ]
  have hL' : 2≤l+1 := (by norm_num : 2≤3).trans hL
  have h := integral_crossoverRankOneFreeReference_eq_volume (sq_nonneg ‖a‖) hδ hδ₁ hq hW hL' F
    (measurable_crossoverRankOneFreeRegularReferenceTest hL ρ k a m hg)
  have hν : (crossoverGaussianBlockLaw (l+1)).prod (crossoverGaussianBlockLaw (l+1))=ν := rfl
  have hMap : (∫ x : Ω, F (crossoverRankOneFreeReferenceCoordinates q W x) ∂ν)=
      (Z.toReal⁻¹:ℂ)^2*(∫ x : V, (E x:ℂ)*F x ∂μ) := by
    dsimp only at h
    rwa [hν] at h
  have hI : (∫ x : Ω,
        crossoverRankOneCutRegularTest ρ k a m (fun p ↦ g (unitIntervalNormalizedExponentialPath 1 p.1)) x*
        crossoverRankOneReferenceRadialRatio k a m x ∂ν) =
      ∫ x : Ω, F (crossoverRankOneFreeReferenceCoordinates q W x) ∂ν :=
    integral_congr_ae (ae_of_all _ fun x ↦ (crossoverRankOneFreeRegularReferenceTest_reference_eq _ _ _ _ _ x).symm)
  obtain ⟨hZ,hTop,_⟩ := map_crossoverRankOneFreeReferenceCoordinates_eq_density (sq_nonneg ‖a‖)
    hδ hδ₁ hq hW hL'
  have hZ₀ : (Z.toReal:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr ⟨hZ,hTop⟩)
  rw [hI,hMap]
  change c₀*(Z.toReal:ℂ)^2*(w*((Z.toReal⁻¹:ℂ)^2*(∫ x : V, (E x:ℂ)*F x ∂μ)))=_
  have hScale (u : ℂ) : c₀*(Z.toReal:ℂ)^2*(w*((Z.toReal⁻¹:ℂ)^2*u))=c₀*(w*u) := by
    rw [inv_pow]
    field_simp [hZ₀]
  rw [hScale,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ crossoverRankOnePhysicalFreeRegularTest_eq_weightedReference ρ k a ha' m g x (hD x)

end NHBandPoisson
