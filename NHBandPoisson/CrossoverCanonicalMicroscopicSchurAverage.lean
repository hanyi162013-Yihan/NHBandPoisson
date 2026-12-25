module

public import NHBandPoisson.CrossoverCanonicalMicroscopicPinAverage

/-! Full product Wishart estimate for the physically normalized,
translated canonical Schur integral under explicit microscopic
source, angular inverse and scalar prefactor bounds. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F" => Fin 2
local notation "M" => Matrix F F ℂ
local notation "J[" l "]" => Fin (l+1)
local notation "U[" l "]" => (GinibreHermitianComponent 2 → RingIncrements (l+1))

theorem exists_canonicalRankTwo_micro_schur_global_average (D Z₀ A₀ V N : ℝ) (hV : 0≤V) (hN : 0≤N)
    {η : ℝ} (hη : 0<η) (hSmall : η^2≤1/4) (hCap : η^2≤Real.exp (-1)) :
    ∃ K : ℝ, 0<K ∧ ∀ {l W : ℕ}, 3≤l+1 → 4096≤W → 2*((8/3:ℝ)*η⁻¹^2) ≤ (W:ℝ) → (l+1:ℝ)/(W:ℝ) ≤ D →
      ∃ α β : U[l] → ℂ,
      ∀ (x : (J[l] → M) → U[l]) (Y : (J[l] → M) → J[l] → ComplexUnitary F)
        (s : (J[l] → M) → ℂ) (z : (J[l] → M) → F → ℂ),
      let B R := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout (x R)))
      let H : M := !![0,1;0,0]
      let P R := ginibreRingPhysicalSchurCost (x R) H
      let d R := α (x R)*z R 1-β (x R)*z R 0
      let A R := Matrix.diagonal (z R)-d R • H
      let X (R : J[l] → M) := fun i ↦ R i-ginibreRingRadialShift (z R) (Y R) i
      let C R := crossoverSchurPinSpecialMatrix (z R) (A R) (ginibreGramBlockAmplitude (B R))
        (ginibreGramBlockComplement (B R)) (X R) (Y R)
      let Δ R := (ginibreTangentFourierDeterminant l (‖s R‖^2):ℂ)^4
      let c R := ((l+1:ℝ)/P R)*ginibreRingPhysicalSchurTriangularWeight (x R) (s R) (z R) (W:ℝ) (fun _ ↦ -d R)
      let μ := Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W 2)
      (∀ R, (l+1:ℝ)*(∑ i, ‖z R i‖^2)≤Z₀) →
      (∀ R, ginibreRingPhysicalSchurCost (x R) (A R)≤A₀) →
      (∀ R i, ‖(ginibreRingAngularLower (Y R) i)⁻¹‖≤V) →
      (∀ R, ‖c R‖/‖Δ R‖≤N) →
      (∫⁻ R, ENNReal.ofReal ‖ginibreCanonicalShiftedSchurIntegral (s R) (z R) (W:ℝ) (x R) R (Y R) -
        c R • ((C R).det/Δ R)‖ ∂μ) ≤ ENNReal.ofReal (K/(W:ℝ)) := by
  obtain ⟨K,hK,hEst⟩ := exists_canonicalRankTwo_micro_wick_global_average D Z₀ A₀ V hV hη hSmall hCap
  refine ⟨(1+N)*K,by positivity,?_⟩
  intro l W hL hWide hBand hRatio
  choose prec α β hpos heq hid using (fun x : U[l] ↦ exists_ginibreCanonicalShiftedSchurIntegral_rankTwo_wick_with_precision x)
  refine ⟨α,β,?_⟩
  intro x Y s z B H P d A X C Δ c μ hz hA hInv hPref
  have hW : (0:ℝ)<W := by exact_mod_cast (by omega : 0<W)
  let p R := crossoverSchurPinSpecialPolynomial (z R) (A R) H (ginibreGramBlockAmplitude (B R))
    (ginibreGramBlockComplement (B R)) (X R) (Y R)
  let wick R := crossoverSchurPinWickSum (Real.toNNReal ((2*((W:ℝ)*P R))⁻¹)) (p R)
  have hM := hEst hL hWide hBand hRatio x Y z A hz hA hInv
  change (∫⁻ R, ENNReal.ofReal ‖wick R-(C R).det‖ ∂μ) ≤ _ at hM
  have hr (R : J[l] → M) : ENNReal.ofReal ‖ginibreCanonicalShiftedSchurIntegral (s R) (z R) (W:ℝ) (x R) R (Y R)-
        c R • ((C R).det/Δ R)‖ ≤ ENNReal.ofReal (1+N)*ENNReal.ofReal ‖wick R-(C R).det‖ := by
    have hh := hid (x R) hW (s R) (z R) R (Y R)
    dsimp only at hh
    rw [heq (x R)] at hh
    change ginibreCanonicalShiftedSchurIntegral (s R) (z R) (W:ℝ) (x R) R (Y R)=c R • (wick R/Δ R) at hh
    rw [hh,← smul_sub,← sub_div,norm_smul,norm_div,← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (‖c R‖/‖Δ R‖)*‖wick R-(C R).det‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((hPref R).trans (by linarith)) (norm_nonneg _)
  apply (lintegral_mono hr).trans
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply (mul_le_mul' le_rfl hM).trans_eq
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem exists_canonicalRankTwo_micro_schur_angularChart_average (D Z₀ A₀ N : ℝ) (hN : 0≤N)
    {η : ℝ} (hη : 0<η) (hSmall : η^2≤1/4) (hCap : η^2≤Real.exp (-1)) :
    ∃ K : ℝ, 0<K ∧ ∀ {l W : ℕ}, 3≤l+1 → 4096≤W → 2*((8/3:ℝ)*η⁻¹^2) ≤ (W:ℝ) → (l+1:ℝ)/(W:ℝ) ≤ D →
      ∃ α β : U[l] → ℂ,
      ∀ (x : (J[l] → M) → U[l]) (Y : (J[l] → M) → J[l] → ComplexUnitary F)
        (s : (J[l] → M) → ℂ) (z : (J[l] → M) → F → ℂ),
      let B R := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout (x R)))
      let H : M := !![0,1;0,0]
      let P R := ginibreRingPhysicalSchurCost (x R) H
      let d R := α (x R)*z R 1-β (x R)*z R 0
      let A R := Matrix.diagonal (z R)-d R • H
      let X (R : J[l] → M) := fun i ↦ R i-ginibreRingRadialShift (z R) (Y R) i
      let C R := crossoverSchurPinSpecialMatrix (z R) (A R) (ginibreGramBlockAmplitude (B R))
        (ginibreGramBlockComplement (B R)) (X R) (Y R)
      let Δ R := (ginibreTangentFourierDeterminant l (‖s R‖^2):ℂ)^4
      let c R := ((l+1:ℝ)/P R)*ginibreRingPhysicalSchurTriangularWeight (x R) (s R) (z R) (W:ℝ) (fun _ ↦ -d R)
      let μ := Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W 2)
      (∀ R, (l+1:ℝ)*(∑ i, ‖z R i‖^2)≤Z₀) →
      (∀ R, ginibreRingPhysicalSchurCost (x R) (A R)≤A₀) →
      (∀ R i, ‖((Y R ((finRotate (l+1)).symm i))⁻¹*Y R i).val-1‖ +
        ‖((Y R (finRotate (l+1) i))⁻¹*Y R i).val-1‖ ≤ 1) →
      (∀ R, ‖c R‖/‖Δ R‖≤N) →
      (∫⁻ R, ENNReal.ofReal ‖ginibreCanonicalShiftedSchurIntegral (s R) (z R) (W:ℝ) (x R) R (Y R) -
        c R • ((C R).det/Δ R)‖ ∂μ) ≤ ENNReal.ofReal (K/(W:ℝ)) := by
  obtain ⟨K,hK,h⟩ := exists_canonicalRankTwo_micro_schur_global_average D Z₀ A₀ (5/3) N
    (by norm_num) hN hη hSmall hCap
  refine ⟨K,hK,?_⟩
  intro l W hL hw hb hr
  obtain ⟨α,β,hh⟩ := h hL hw hb hr
  refine ⟨α,β,?_⟩
  intro x Y s z B H P d A X C Δ c μ hz ha hy hn
  exact hh x Y s z hz ha (fun R i ↦ crossoverSchurPin_angularInverse_le hL (Y R) i (hy R i)) hn

end NHBandPoisson
