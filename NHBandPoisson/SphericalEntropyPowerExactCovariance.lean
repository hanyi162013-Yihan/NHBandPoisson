module

public import NHBandPoisson.EntropyPowerRadialMoments
public import NHBandPoisson.EntropyPowerScoreCovariance
public import NHBandPoisson.UnitExponentialScoreCovariance

/-! An exact finite-width mixed moment follows by separating the
two score products into their radial and spherical parts. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory

namespace NHBandPoisson

set_option maxHeartbeats 2300000 in
theorem entropyPowerScoreCovariance_eq_radial_and_spherical (n k : ℕ) :
    entropyPowerScoreCovariance k =
      (∫ u, centeredSphericalEntropyFluctuation n u * centeredSphericalPowerCoordinate n k u
        ∂sphericalCoordinateShareLaw (n + 1)) * scaledGammaMoment n (k + 1) +
        ∫ a, entropyRadialResidual n a * powerRadialResidual n k a ∂scaledGammaMassLaw n := by
  let I := Fin (n + 1)
  let μ := unitExpSample (n + 1)
  let U (x : I → ℝ) := normalizeCoordinateWeights x
  let A (x : I → ℝ) := powerAverage 1 x
  let E := centeredSphericalEntropyFluctuation n
  let P := centeredSphericalPowerCoordinate n k
  let R := entropyRadialResidual n
  let S := powerRadialResidual n k
  let F := unitExpScoreLinearFluctuation exponentialEntropyScore (n + 1)
  let G := unitExpScoreLinearFluctuation (exponentialPowerScore k) (n + 1)
  let B₁ (x : I → ℝ) := E (U x) * A x
  let B₂ (x : I → ℝ) := P (U x) * (A x) ^ k
  let C₁ (x : I → ℝ) := R (A x)
  let C₂ (x : I → ℝ) := S (A x)
  have hE := (continuous_centeredSphericalEntropyFluctuation n).measurable
  have hP := (continuous_centeredSphericalPowerCoordinate n k).measurable
  have hR := (continuous_entropyRadialResidual n).measurable
  have hS := (continuous_powerRadialResidual n k).measurable
  have hA : MeasurePreserving A μ (scaledGammaMassLaw n) :=
    ⟨measurable_powerAverage (n + 1) 1, map_unitExpSample_mean n⟩
  have hPos : ∀ᵐ x ∂μ, 0 < A x := hA.quasiMeasurePreserving.ae (ae_scaledGammaMassLaw_pos n)
  have hF : F =ᵐ[μ] B₁ + C₁ := hPos.mono fun x hx ↦ unitExpEntropyScore_eq_centered_radial n x hx
  have hG : G =ᵐ[μ] B₂ + C₂ := hPos.mono fun x hx ↦ unitExpPowerScore_eq_centered_radial n k x hx
  have hF₂ : MemLp F 2 μ := memLp_unitExpScoreLinearFluctuation_two _ _ memLp_exponentialEntropyScore_two
  have hG₂ : MemLp G 2 μ := memLp_unitExpScoreLinearFluctuation_two _ _ (memLp_exponentialPowerScore_two k)
  have hC₁ : MemLp C₁ 2 μ := (memLp_entropyRadialResidual_two n).comp_measurePreserving hA
  have hC₂ : MemLp C₂ 2 μ := (memLp_powerRadialResidual_two n k).comp_measurePreserving hA
  have hB₁ : MemLp B₁ 2 μ := (memLp_congr_ae (hF.mono fun _ hx ↦ sub_eq_of_eq_add hx)).mp (hF₂.sub hC₁)
  have hB₂ : MemLp B₂ 2 μ := (memLp_congr_ae (hG.mono fun _ hx ↦ sub_eq_of_eq_add hx)).mp (hG₂.sub hC₂)
  have hBB : (∫ x, B₁ x * B₂ x ∂μ) =
      (∫ u, E u * P u ∂sphericalCoordinateShareLaw (n + 1)) * scaledGammaMoment n (k + 1) := by
    have hTerm (x : I → ℝ) : B₁ x * B₂ x = (E (U x) * P (U x)) * A x ^ (k + 1) := by
      dsimp [B₁, B₂]
      rw [pow_succ]
      ring
    simp_rw [hTerm]
    have hBP : Measurable (fun u ↦ E u * P u) := hE.mul hP
    have hA' : Measurable (fun a : ℝ ↦ a ^ (k + 1)) := measurable_id.pow_const _
    have h := integral_unitExpSample_share_mul_radial n hBP hA'
    change (∫ x, E (U x) * P (U x) * A x ^ (k + 1) ∂μ) =
      (∫ u, E u * P u ∂sphericalCoordinateShareLaw (n + 1)) *
        ∫ a : ℝ, a ^ (k + 1) ∂scaledGammaMassLaw n at h
    rw [h, integral_scaledGammaMassLaw_pow_exact]
  have hBC : (∫ x, B₁ x * C₂ x ∂μ) = 0 := by
    have hTerm (x : I → ℝ) : B₁ x * C₂ x = E (U x) * (A x * S (A x)) := mul_assoc _ _ _
    simp_rw [hTerm]
    have hb : Measurable (fun a : ℝ ↦ a * S a) := measurable_id.mul hS
    have h := integral_unitExpSample_share_mul_radial n hE hb
    change (∫ x, E (U x) * (A x * S (A x)) ∂μ) =
      (∫ u, E u ∂sphericalCoordinateShareLaw (n + 1)) * ∫ a, a * S a ∂scaledGammaMassLaw n at h
    rw [h, show (∫ u, E u ∂sphericalCoordinateShareLaw (n + 1)) = 0 from
      integral_centeredSphericalEntropyFluctuation n, zero_mul]
  have hCB : (∫ x, C₁ x * B₂ x ∂μ) = 0 := by
    have hTerm (x : I → ℝ) : C₁ x * B₂ x = P (U x) * (R (A x) * A x ^ k) := by
      dsimp [C₁, B₂]
      ring
    simp_rw [hTerm]
    have hb : Measurable (fun a : ℝ ↦ R a * a ^ k) := hR.mul (measurable_id.pow_const k)
    have h := integral_unitExpSample_share_mul_radial n hP hb
    change (∫ x, P (U x) * (R (A x) * A x ^ k) ∂μ) =
      (∫ u, P u ∂sphericalCoordinateShareLaw (n + 1)) * ∫ a, R a * a ^ k ∂scaledGammaMassLaw n at h
    rw [h, show (∫ u, P u ∂sphericalCoordinateShareLaw (n + 1)) = 0 from
      integral_centeredSphericalPowerCoordinate n k, zero_mul]
  have hCC : (∫ x, C₁ x * C₂ x ∂μ) = ∫ a, R a * S a ∂scaledGammaMassLaw n := by
    have hm : Measurable (fun a ↦ R a * S a) := hR.mul hS
    rw [← hA.map_eq]
    exact (integral_map hA.aemeasurable hm.aestronglyMeasurable).symm
  have hFG : (∫ x, F x * G x ∂μ) = entropyPowerScoreCovariance k :=
    (integral_unitExpScoreLinearFluctuation_mul (Nat.succ_pos n) continuous_exponentialEntropyScore.measurable
      (continuous_exponentialPowerScore k).measurable memLp_exponentialEntropyScore_two
      (memLp_exponentialPowerScore_two k) integral_exponentialEntropyScore (integral_exponentialPowerScore k)).trans
      (integral_exponentialEntropyScore_mul_powerScore k)
  have hExpand : (fun x ↦ F x * G x) =ᵐ[μ]
      fun x ↦ (B₁ x * B₂ x + B₁ x * C₂ x) + (C₁ x * B₂ x + C₁ x * C₂ x) := by
    filter_upwards [hF, hG] with x hx hy
    rw [hx, hy, Pi.add_apply, Pi.add_apply]
    ring
  have a₁ := hB₁.integrable_mul hB₂
  have a₂ := hB₁.integrable_mul hC₂
  have a₃ := hC₁.integrable_mul hB₂
  have a₄ := hC₁.integrable_mul hC₂
  have e := integral_add (a₁.add a₂) (a₃.add a₄)
  have e₁ := integral_add a₁ a₂
  have e₂ := integral_add a₃ a₄
  simp only [Pi.add_apply, Pi.mul_apply] at e
  simp only [Pi.mul_apply] at e₁ e₂
  rw [← hFG, integral_congr_ae hExpand, e, e₁, e₂,
    hBB, hBC, hCB, hCC, add_zero, zero_add]

theorem integral_centeredSphericalEntropy_mul_power_exact (n k : ℕ) :
    let w : ℝ := ((n + 1 : ℕ) : ℝ)
    (∫ u, centeredSphericalEntropyFluctuation n u * centeredSphericalPowerCoordinate n k u
      ∂sphericalCoordinateShareLaw (n + 1)) =
      (k.factorial : ℝ) * (((k + 1 : ℕ) : ℝ) * (harmonic k : ℝ) - (k : ℝ) -
        (w + (k : ℝ)) * ((harmonic (n + k + 1) : ℝ) - (harmonic (n + 1) : ℝ))) /
        scaledGammaMoment n (k + 1) := by
  intro w
  have h := entropyPowerScoreCovariance_eq_radial_and_spherical n k
  rw [integral_entropyRadialResidual_mul_powerRadialResidual, entropyPowerScoreCovariance] at h
  apply (eq_div_iff (scaledGammaMoment_pos n (k + 1)).ne').mpr
  change _ * scaledGammaMoment n (k + 1) = _
  dsimp [w]
  simp only [Nat.cast_add, Nat.cast_one] at h ⊢
  linear_combination -h

end NHBandPoisson
