module

public import NHBandPoisson.CrossoverArcCompanionPhysicalChart
public import NHBandPoisson.CrossoverArcPrincipalMarginalPositivity
public import NHBandPoisson.CrossoverArcGaugedPathTest

/-! A nonnegative test of the pinned log-mass path has the same
normalization as the untested companion density. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate

namespace NHBandPoisson

variable {l k m n : ℕ}
local notation "J" => Fin (l+1)
local notation "X" => Fin l→ℝ
local notation "P" => C(unitInterval,ℝ)

theorem crossoverArcSpatialCompanionDensityMarkedPathTest_eq_signedChart
    (hl : 3≤l+1) (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1)
    (β g : J→ℂ) (hg : ∃ i,g i≠0) (σ w gauge : ℂ)
    (hσ : (k+1:ℝ)*(l+1:ℝ)*‖σ‖^2=1)
    {ε ρ : ℝ} (hρ : 2*ε≤ρ) (hπ : ρ≤Real.pi)
    (ψ : P→ℝ) (hψ : Measurable ψ) (hψ₀ : ∀ p,0≤ψ p) (hψ₁ : ∀ p,ψ p≤1)
    (hTop : ∀ (D : Finset J) (j : ℤ), (∫⁻ v,crossoverArcCompanionDefectSector ε D k β g (σ*w) gauge j v) ≠ ⊤) :
    crossoverArcSpatialCompanionDensityMarkedPathTest h hm β g σ w gauge
      (fun x ↦ ENNReal.ofReal (ψ (crossoverRankOneFreeLogPath x))) =
      ENNReal.ofReal (Real.pi⁻¹*
        (crossoverArcCompanionChartIntegral k β g (σ*w) gauge
          (crossoverArcPinnedLogPathTest (fun p ↦ (ψ p:ℂ))) crossoverPinnedRankOnePrincipalChart).re) := by
  let τ := ((2*Real.pi)⁻¹)^l
  let C := crossoverRankOnePhysicalNormalization l k 0
  let F := schurFlagReferenceVolumeFactor (1+m) 1
  let S := crossoverRankOneSchurConstraintConstant k l 0
  let φ (x : X) := ψ (crossoverRankOneFreeLogPath x)
  let G := crossoverArcCompanionChartIntegral k β g (σ*w) gauge
    (crossoverArcPinnedLogPathTest (fun p ↦ (ψ p:ℂ))) crossoverPinnedRankOnePrincipalChart
  have hφ : Measurable φ := hψ.comp continuous_crossoverRankOneFreeLogPath.measurable
  let L := crossoverArcCompanionAngularMarginal k β g (σ*w) gauge crossoverPinnedRankOnePrincipalChart
  have hPos : ∀ᵐ x : X,0≤(L x).re :=
    ae_crossoverArcCompanionPrincipalAngularMarginal_nonneg hl k β g hg (σ*w) gauge
  have hL : Measurable (fun x : X ↦ ENNReal.ofReal (φ x)*ENNReal.ofReal (L x).re) :=
    hφ.ennreal_ofReal.mul (Complex.continuous_re.measurable.comp
      (measurable_crossoverArcCompanionAngularMarginal hl k β g (σ*w) gauge
        measurableSet_crossoverPinnedRankOnePrincipalChart)).ennreal_ofReal
  have hRead : (fun (_ : ℤ) (v : Fin l→ℝ×ℝ) ↦ (φ (fun i ↦ (v i).1):ℂ)) =
      crossoverArcPinnedLogPathTest (fun p ↦ (ψ p:ℂ)) := by
    funext j v
    rw [crossoverArcPinnedLogPathTest_eq_free_positive]
  have hInt : (∫⁻ x,ENNReal.ofReal (φ x)*ENNReal.ofReal (L x).re)=ENNReal.ofReal (C*G.re) := by
    have hEq := lintegral_crossoverArcCompanionAngularMarginal_principal_mul_test hl k β g (σ*w) gauge
      hρ hπ hTop hPos φ hφ (fun _ ↦ hψ₀ _) (fun _ ↦ hψ₁ _)
    rw [hRead] at hEq
    exact hEq
  have hτ : 0≤τ := by unfold τ; positivity
  have hFS :
      (∫⁻ x : X,ENNReal.ofReal (φ x)*crossoverArcFreeCompanionIntegrand k β g (σ*w) gauge x)=
        ENNReal.ofReal (τ*C*G.re) := by
    have hE (x : X) : crossoverArcFreeCompanionIntegrand k β g (σ*w) gauge x=
        ENNReal.ofReal τ*ENNReal.ofReal (L x).re := by
      rw [crossoverArcFreeCompanionIntegrand_eq_angularMarginal (by omega)]
      exact ENNReal.ofReal_mul hτ
    simp_rw [hE]
    rw [show (∫⁻ x : X,ENNReal.ofReal (φ x)*(ENNReal.ofReal τ*ENNReal.ofReal (L x).re))=
      ∫⁻ x : X,ENNReal.ofReal τ*(ENNReal.ofReal (φ x)*ENNReal.ofReal (L x).re) by
        apply lintegral_congr; intro x; ac_rfl]
    rw [lintegral_const_mul _ hL,hInt,← ENNReal.ofReal_mul hτ,mul_assoc]
  have hS : S≠⊤ := by
    unfold S crossoverRankOneSchurConstraintConstant
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp [Nat.factorial_ne_zero])) (by simp)) ENNReal.ofReal_ne_top
  have hF : 0≤F := by unfold F schurFlagReferenceVolumeFactor; positivity
  have hmN : 1+m=(k+1)*(l+1) := by rw [hm,← h,Nat.add_comm 1 k,Nat.mul_comm]
  have hPref : ‖σ‖^2*(F*(τ*S.toReal*C))=Real.pi⁻¹ := by
    unfold F
    rw [hmN]
    exact crossoverArcCenteredCompanionPrefactor_eq_pi_inv l k σ hσ
  rw [← crossoverArcSpatialCompanionDensityMarkedPathTest_eq_freePinnedIntegral hl h hm β g hg σ w gauge
    (fun x ↦ ENNReal.ofReal (φ x)) hφ.ennreal_ofReal]
  change ENNReal.ofReal (‖σ‖^2)*ENNReal.ofReal F*S*
    (∫⁻ x : X,ENNReal.ofReal (φ x)*crossoverArcFreeCompanionIntegrand k β g (σ*w) gauge x)=_
  rw [hFS]
  change ENNReal.ofReal (‖σ‖^2)*ENNReal.ofReal F*S*ENNReal.ofReal (τ*C*G.re)=
    ENNReal.ofReal (Real.pi⁻¹*G.re)
  nth_rw 1 [← ENNReal.ofReal_toReal hS]
  rw [← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hF),
    ← ENNReal.ofReal_mul (by positivity)]
  have he : ‖σ‖^2*F*S.toReal*(τ*C*G.re)=(‖σ‖^2*(F*(τ*S.toReal*C)))*G.re := by ring
  rw [he,hPref]

theorem crossoverRingArcSpatialCompanionDensityPathTest_eq_signedChart
    (hl : 3≤l+1) (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1)
    (A : Finset J) (hA : A.Nonempty) (a : J→ℂ) (σ z w : ℂ) (b : ℂ→ℂ)
    (hσ : (k+1:ℝ)*(l+1:ℝ)*‖σ‖^2=1)
    {ε ρ : ℝ} (hρ : 2*ε≤ρ) (hπ : ρ≤Real.pi)
    (ψ : P→ℝ) (hψ : Measurable ψ) (hψ₀ : ∀ p,0≤ψ p) (hψ₁ : ∀ p,ψ p≤1) :
    let β (i : J) := crossoverRingArcSpatialSite (k:=k) A a σ z (i,0)
    let g (i : J) := if i∈A then (1:ℂ) else 0
    let gauge := -w*conj (b z)
    (∀ (D : Finset J) (j : ℤ), (∫⁻ v,crossoverArcCompanionDefectSector ε D k β g (σ*w) gauge j v) ≠ ⊤) →
    crossoverRingArcSpatialCompanionDensityPathTest h hm A a σ z w b
      (fun x ↦ ENNReal.ofReal (ψ (crossoverRankOneFreeLogPath x))) =
      ENNReal.ofReal (Real.pi⁻¹*
        (crossoverArcCompanionChartIntegral k β g (σ*w) gauge
          (crossoverArcPinnedLogPathTest (fun p ↦ (ψ p:ℂ))) crossoverPinnedRankOnePrincipalChart).re) := by
  intro β g gauge hTop
  have hg : ∃ i,g i≠0 := by
    obtain ⟨i,hi⟩ := hA
    exact ⟨i,by simp [g,hi]⟩
  exact crossoverArcSpatialCompanionDensityMarkedPathTest_eq_signedChart hl h hm β g hg
    σ w gauge hσ hρ hπ ψ hψ hψ₀ hψ₁ hTop

end NHBandPoisson
