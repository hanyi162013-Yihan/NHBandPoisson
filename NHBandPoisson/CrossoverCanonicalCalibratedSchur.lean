module

public import NHBandPoisson.CrossoverCanonicalMicroscopicCoordinates
public import NHBandPoisson.CrossoverPhysicalBorderComparison
public import NHBandPoisson.CrossoverCanonicalSchurEnergyTail

/-! The actual microscopic Schur integrand has the calibrated
physical determinant and an explicit scalar extensive factor. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "P" => F×F
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "X" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))
local notation "B" => FlagLowerEntry (k+1)

set_option maxHeartbeats 8200000 in
theorem ginibreCanonicalShiftedSchurIntegrand_eq_calibrated
    (hL : 3≤l+1) (a : ℂ) (ha : ‖a‖^2<1) (d : F→ℂ) (hd : (Matrix.diagonal d).trace=0)
    (W : ℝ) (x : X) (R : J→M) (y : J→U) (u : B→ℂ) {s : ℂ} (hs : s≠0) :
    let σ := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    let z (i : F) := a+(σ:ℂ)*d i
    let A := schurFlagUpperOfSpectral d u
    let T := (σ:ℂ) • A
    let r (j : J) := R j-ginibreRingRadialShift z y j
    let H := ginibreFramePhysicalPrefix x
    let Q := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights H
    let G := ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward x) (ginibrePhysicalFrameForward x) r y a
    let G₀ := ginibreRingGaugedAugmentedFlat l (k+1) a
    let Z := ginibreRingResidualBySite Q T (Matrix.diagonal d) σ*ginibreRingCutAmplitudeTransfer Q
    IsUnit G.det →
    ginibreCanonicalShiftedSchurIntegrand a z W x R y ((σ:ℂ) • u)=
      (Real.exp (crossoverSourcePositiveShiftedExponent W a A x):ℂ)*
      ((G.det/G₀.det)*
        (1+crossoverPhysicalCalibratedPerturbation x y G Z ((1-‖a‖^2:ℝ):ℂ) s).det) := by
  intro σ z A T r H Q G G₀ Z hG
  let B₀ := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
  let Q₀ := ginibreGramBlockAmplitude B₀
  let V₀ := ginibreGramBlockComplement B₀
  obtain ⟨hV,hProj,hInv,hGram⟩ := ginibreCanonicalConeFrame_aligned (k:=k) (l:=l) x
  obtain ⟨Ω,hΩ,hE,hΛ⟩ := exists_ginibreRingAmplitudeGauge_of_site_grams Q₀ Q hInv hGram
  let V := Ω.val*V₀
  have hΩ₁ : Ω.valᴴ*Ω.val=1 := complexUnitary_conjTranspose_mul Ω
  have hΩ₂ : Ω.val*Ω.valᴴ=1 := complexUnitary_mul_conjTranspose Ω
  have hV₁ : Vᴴ*V=1 := by
    simp only [V,Matrix.conjTranspose_mul,Matrix.mul_assoc V₀ᴴ Ω.valᴴ,
      ← Matrix.mul_assoc Ω.valᴴ,hΩ₁,Matrix.one_mul]
    exact hV
  have hP : V*Vᴴ+Q*Qᴴ=1 := by
    calc
      _ = Ω.val*(V₀*V₀ᴴ+Q₀*Q₀ᴴ)*Ω.valᴴ := by
        rw [← hΩ]
        simp only [V,Matrix.conjTranspose_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
      _ = 1 := by rw [hProj,Matrix.mul_one,hΩ₂]
  have hD : Matrix.diagonal z=a • (1:M)+(σ:ℂ) • Matrix.diagonal d := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp only [z,Matrix.diagonal_apply_eq,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
        Matrix.one_apply_eq,mul_one]
    · simp only [Matrix.diagonal_apply_ne _ hij,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
        Matrix.one_apply_ne hij,mul_zero,zero_add]
  have hFrame := crossoverPhysicalBalancedFrame_det_isUnit H (ginibreFramePhysicalPrefix_isUnit_det x) y hs
  have hCal := ginibreRingSpecialRadialFactor_normalized_eq_calibratedBorder hL a ha z x r y T
    (Matrix.diagonal d) σ hD V hV₁ (crossoverPhysicalBalancedFrame H y s) hFrame s hs hP hG
  rw [ginibreCanonicalShiftedSchurIntegrand_eq_microscopic_source a d hd W x R y u]
  change (Real.exp (crossoverSourcePositiveShiftedExponent W a A x):ℂ)*
    (ginibreRingSpecialRadialFactor z (a • (1:M)+T) Q₀ V₀ r y/
      (ginibreTangentFourierDeterminant l (‖a‖^2):ℂ)^Fintype.card P)=_
  rw [← ginibreRingSpecialRadialFactor_amplitude_gauge Ω hE hΛ,hΩ]
  exact congrArg ((Real.exp (crossoverSourcePositiveShiftedExponent W a A x):ℂ)*·) hCal

end NHBandPoisson
