module

public import NHBandPoisson.CrossoverSchurPinMicroscopicEnergy

/-! The physical microscopic radial shift satisfies the global marked
Wick estimate from bounds on the spectral size, Schur cost, and angular
inverses, uniformly in the radial field. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F" => Fin 2
local notation "M" => Matrix F F ℂ
local notation "J[" l "]" => Fin (l+1)
local notation "U[" l "]" => (GinibreHermitianComponent 2 → RingIncrements (l+1))

theorem exists_canonicalRankTwo_micro_wick_global_average (D Z₀ A₀ V : ℝ) (hV : 0≤V) {η : ℝ} (hη : 0<η)
    (hSmall : η^2≤1/4) (hCap : η^2≤Real.exp (-1)) :
    ∃ K : ℝ, 0<K ∧ ∀ {l W : ℕ}, 3≤l+1 → 4096≤W → 2*((8/3:ℝ)*η⁻¹^2) ≤ (W:ℝ) → (l+1:ℝ)/(W:ℝ) ≤ D →
      ∀ (x : (J[l] → M) → U[l]) (Y : (J[l] → M) → J[l] → ComplexUnitary F)
        (z : (J[l] → M) → F → ℂ) (A : (J[l] → M) → M),
      let B R := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout (x R)))
      let Q R := ginibreGramBlockAmplitude (B R)
      let U R := ginibreGramBlockComplement (B R)
      let H : M := !![0,1;0,0]
      let P R := ginibreRingPhysicalSchurCost (x R) H
      let X (R : J[l] → M) := fun i ↦ R i-ginibreRingRadialShift (z R) (Y R) i
      let C R := crossoverSchurPinSpecialMatrix (z R) (A R) (Q R) (U R) (X R) (Y R)
      let p R := crossoverSchurPinSpecialPolynomial (z R) (A R) H (Q R) (U R) (X R) (Y R)
      let μ := Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W 2)
      (∀ R, (l+1:ℝ)*(∑ i, ‖z R i‖^2)≤Z₀) →
      (∀ R, ginibreRingPhysicalSchurCost (x R) (A R)≤A₀) →
      (∀ R i, ‖(ginibreRingAngularLower (Y R) i)⁻¹‖≤V) →
      (∫⁻ R, ENNReal.ofReal ‖crossoverSchurPinWickSum (Real.toNNReal ((2*((W:ℝ)*P R))⁻¹)) (p R)-(C R).det‖ ∂μ) ≤
        ENNReal.ofReal (K/(W:ℝ)) := by
  obtain ⟨K,hK,hEst⟩ := exists_canonicalRankTwo_marked_wick_global_average D (Real.sqrt 2*V*Z₀)
    (4*(2*Z₀+2/3*A₀)) hη hSmall hCap
  refine ⟨K,hK,?_⟩
  intro l W hL hWide hBand hRatio x Y z A B Q U H P X C p μ hz hA hInv
  let S (R : J[l] → M) (i : J[l]) := -ginibreRingRadialShift (z R) (Y R) i
  apply hEst hL hWide hBand hRatio x Y z A S
  · intro R
    let m := ∑ i, ‖z R i‖^2
    have hm : 0≤m := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hdiag : ‖Matrix.diagonal (z R)‖^2≤m := by
      rw [Matrix.l2_opNorm_diagonal]
      have hh : ‖z R‖≤Real.sqrt m := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
        (fun i ↦ Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖z R i‖) (Finset.mem_univ i)))
      exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq (Real.sq_sqrt hm)
    have ht (i : J[l]) : crossoverSchurPinHS (S R i)≤Real.sqrt 2*m*V := by
      apply (crossoverSchurPinHS_radialShift_le (z R) (Y R) i).trans
      exact mul_le_mul (mul_le_mul_of_nonneg_left hdiag (Real.sqrt_nonneg _)) (hInv R i) (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hm)
    apply (Finset.sum_le_sum (fun i (_ : i∈Finset.univ) ↦ ht i)).trans
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    have h := mul_le_mul_of_nonneg_left (hz R) (mul_nonneg (Real.sqrt_nonneg 2) hV)
    change Real.sqrt 2*V*((l+1:ℝ)*m)≤_ at h
    nlinarith only [h]
  · intro R
    obtain ⟨hCov,hCost⟩ := canonicalRankTwoPin_mean_cost hL (x R)
    have he := crossoverSchurPinDiagonalEnergy_le_source (z R) (A R) (Q R) (U R) (X R) (Y R)
      (ginibreCanonicalConeFrame_aligned (x R)).1 hCov
    dsimp only at he
    rw [hCost] at he
    apply he.trans
    push_cast
    nlinarith only [hz R,hA R,Finset.sum_nonneg (fun i (_ : i∈Finset.univ) ↦ sq_nonneg ‖z R i‖)]

end NHBandPoisson
