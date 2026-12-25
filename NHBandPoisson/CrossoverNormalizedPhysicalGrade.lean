module

public import NHBandPoisson.GinibrePhysicalGradePolynomial
public import NHBandPoisson.GinibrePhysicalResidualPrefactor
public import NHBandPoisson.CrossoverPhysicalResidualCircle

/-! In Fourier units the physical interpolation has the retained scalar
factor at zero and the actual special determinant at one. Its circle
envelope is uniform in the ring length, with an arbitrarily small
quadratic growth coefficient on the circle. -/

@[expose] public noncomputable section

open Matrix
open scoped Polynomial Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix (F[k]) (F[k]) ℂ
local notation "V[" k "," l "]" => Matrix (J[l]×F[k]) (F[k]) ℂ
local notation "X₀[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))

set_option maxHeartbeats 3800000 in
theorem exists_ginibreNormalizedPhysicalGradePolynomial_reserve
    (k : ℕ) {δ β τ θ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hβ : 0≤β) (hτ : 0≤τ) (hθ : 0<θ) :
    ∃ b : ℕ, 0<b ∧ ∃ d K : ℝ, 0<d ∧ 0≤K ∧ ∀ {l : ℕ}, 3≤l+1 → b≤l+1 →
      ∀ (x : X₀[k,l]), x∈ginibreFrameClippingBox β →
      ∀ a : ℂ, δ≤1-‖a‖^2 → ∀ z : F[k] → ℂ, (∀ j, ‖z j‖≤1 ∧ ‖z j-a‖≤d) →
      ∀ (S : J[l] → M[k]) (Y : J[l] → ComplexUnitary (F[k])),
      let g := ginibrePhysicalFrameBackward x
      let h := ginibrePhysicalFrameForward x
      (∀ i, ‖g i-1‖≤d ∧ ‖h i-1‖≤d ∧ ‖S i-1‖≤d) →
      (∀ i, ‖((Y i)⁻¹*Y (finRotate (l+1) i)).val-1‖≤d) →
      ∀ (T Z : M[k]) (ε : ℝ), Matrix.diagonal z=a • (1:M[k])+(ε:ℂ) • Z →
      ∀ (U : Matrix (J[l]×F[k]) (Fin ((k+1)*l)) ℂ), Uᴴ*U=1 →
      let H := ginibreFramePhysicalPrefix x
      let V : V[k,l] := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights H
      U*Uᴴ+V*Vᴴ=1 →
      let R (i : J[l]) := S i-ginibreRingRadialShift z Y i
      let Δ := (ginibreTangentFourierDeterminant l (‖a‖^2):ℂ)^(Fintype.card (F[k]×F[k]))
      let G := ginibreRingGaugedAugmented g h R Y a
      let G₀ := ginibreRingGaugedAugmentedFlat l (k+1) a
      let j := ginibreGreedyIntervalCount (ginibreFrameTangentIntervalTransferLog x) τ
      ∃ p : ℂ[X],
        p.eval 1=ginibreRingSpecialRadialFactor z (a • (1:M[k])+T) V U R Y/Δ ∧
        p.eval 0=ginibreRingClosedScalarNormalized a z x S Y ∧
        ∀ ω : ℂ, ‖p.eval ω‖≤‖(ginibreFramePhysicalJacobian x)^(k+1)‖*‖G.det/G₀.det‖*
          Real.exp (K*(1+(j:ℝ))+θ*‖ω‖^2*ginibreRingResidualScaleSq V T Z ε) := by
  obtain ⟨b,hb,d₁,K,hd₁,hK,Hcircle⟩ :=
    exists_norm_det_ginibrePhysicalResidual_circle_le_reserve k hδ hβ hτ hθ
  obtain ⟨d₂,_,hd₂,_,Hinv⟩ := exists_ginibreRingAugmentedRadialChart (k+1) (Nat.succ_pos k) hδ
  let d := min d₁ d₂
  refine ⟨b,hb,d,K,lt_min hd₁ hd₂,hK,?_⟩
  intro l hL hbL x hx a ha z hz S Y g h hField hY T Z ε hZ U hU H V hP R Δ G G₀ j
  have hsmall {r : ℝ} (hr : d≤r) :
      (∀ j, ‖z j‖≤1 ∧ ‖z j-a‖≤r) ∧
      (∀ i, ‖g i-1‖≤r ∧ ‖h i-1‖≤r ∧ ‖S i-1‖≤r) ∧
      (∀ i, ‖((Y i)⁻¹*Y (finRotate (l+1) i)).val-1‖≤r) :=
    ⟨fun i ↦ ⟨(hz i).1,(hz i).2.trans hr⟩,
      fun i ↦ ⟨(hField i).1.trans hr,(hField i).2.1.trans hr,(hField i).2.2.trans hr⟩,
      fun i ↦ (hY i).trans hr⟩
  obtain ⟨hz₁,hf₁,hu₁⟩ := hsmall (min_le_left d₁ d₂)
  obtain ⟨hz₂,hf₂,hu₂⟩ := hsmall (min_le_right d₁ d₂)
  obtain ⟨_,hA,_,_,_⟩ := Hinv l hL a ha z g h S Y hz₂ hf₂ hu₂
  have hG : IsUnit G.det := by
    unfold G
    rwa [det_ginibreRingGaugedAugmented_eq_ungauged]
  obtain ⟨Q,Y₁,W,hQ,hY₁⟩ := exists_ginibreCyclePairedNormalFrames l (ginibreFrameTensorPhysicalPrefix x)
    (ginibreFrameTensorPhysicalPrefix_isUnit x) (ginibreFrameTensorPhysicalPrefix_mass x)
  obtain ⟨p₀,hEval,hOne,hZero⟩ := exists_ginibrePhysicalGradePolynomial_endpoints hL hδ hδ' a ha z x S Y T Z ε hZ
    U hU hP Q hQ hG
  let p := Polynomial.C Δ⁻¹*p₀
  have hΔ₀ : 0<ginibreTangentFourierDeterminant l (‖a‖^2) :=
    ginibreTangentFourierDeterminant_pos (sq_nonneg _) hδ hδ' (by linarith only [ha]) l
  have hΔ : Δ≠0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hΔ₀.ne')
  have hp (ω : ℂ) : p.eval ω=p₀.eval ω/Δ := by
    unfold p
    rw [Polynomial.eval_mul,Polynomial.eval_C,div_eq_mul_inv,mul_comm]
  refine ⟨p,by rw [hp,hOne],?_,?_⟩
  · rw [hp,hZero,mul_comm, mul_div_cancel_right₀ _ hΔ]
  intro ω
  have hD := ginibreRingFlavoredFrameDifference_in_modes H
  have hRaw := Hcircle hL hbL x hx a ha z hz₁ S Y hf₁ hu₁ T Z ε Q Y₁ W hQ hY₁ ω
  have hPref := ginibrePhysicalResidual_circle_prefactor_le hδ a ha x R Y Q Y₁ W hQ hY₁
  let L := Real.exp (K*(1+(j:ℝ))+θ*‖ω‖^2*ginibreRingResidualScaleSq V T Z ε)
  let S₀ := ginibreCycleFrameAdjoint l (ginibreFrameTensorPhysicalPrefix x)
  let D₀ := S₀*ginibreFlavoredCycleDifference l*S₀⁻¹
  let B₀ := ‖(Y₁ᴴ*D₀*Q).det‖^2*‖G.det‖
  rw [hp,norm_div]
  calc
    _ ≤ (B₀*L)/‖Δ‖ := by
      apply div_le_div_of_nonneg_right _ (norm_nonneg Δ)
      rw [hEval,hD]
      change _≤B₀*L
      unfold B₀ G
      rw [det_ginibreRingGaugedAugmented_eq_ungauged]
      exact hRaw
    _ = (B₀/‖Δ‖)*L := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hPref (Real.exp_nonneg _)

end NHBandPoisson
