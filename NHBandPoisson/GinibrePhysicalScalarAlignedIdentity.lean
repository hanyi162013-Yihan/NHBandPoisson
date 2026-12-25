module

public import NHBandPoisson.GinibrePhysicalScalarIdentity
public import NHBandPoisson.GinibreRingAmplitudeGauge

/-! The scalar factor of a Schur-aligned amplitude frame is determined by
its site Grams. No choice of the amplitude complement enters the result. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "I" => J×F
local notation "M" => Matrix F F ℂ
local notation "P" => F×F
local notation "X" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))

set_option maxHeartbeats 2200000 in
theorem ginibreRingScalarGrade_eq_closedScalarNormalized_of_site_grams (hL : 3≤l+1)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (a : ℂ) (ha : δ≤1-‖a‖^2)
    (z : F → ℂ) (x : X) (S : J → M) (Y : J → ComplexUnitary F)
    (Q : Matrix I F ℂ) (U : Matrix I (Fin ((k+1)*l)) ℂ)
    (hU : Uᴴ*U=1) (hP : U*Uᴴ+Q*Qᴴ=1)
    (hInv : ∀ i, IsUnit (ginibreRingBlockRows Q i).det)
    (hGram : let V := ginibreRingFrameNormalScale l •
        ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
      ∀ i, (ginibreRingBlockRows Q i)ᴴ*ginibreRingBlockRows Q i=
        (ginibreRingBlockRows V i)ᴴ*ginibreRingBlockRows V i) :
    let g := ginibrePhysicalFrameBackward x
    let h := ginibrePhysicalFrameForward x
    let R (i : J) := S i-ginibreRingRadialShift z Y i
    IsUnit (ginibreRingGaugedAugmented g h R Y a).det →
    ginibreRingSpecialRadialFactor (fun _ ↦ a) (a • (1:M)) Q U R Y=
      (ginibreTangentFourierDeterminant l (‖a‖^2):ℂ)^(Fintype.card P)*
        ginibreRingClosedScalarNormalized a z x S Y := by
  intro g h R hA
  let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
  obtain ⟨G,hG,hE,hΛ⟩ := exists_ginibreRingAmplitudeGauge_of_site_grams Q V hInv hGram
  let U₁ := G.val*U
  have hG₁ : G.valᴴ*G.val=1 := Unitary.star_mul_self_of_mem G.property
  have hG₂ : G.val*G.valᴴ=1 := Unitary.mul_star_self_of_mem G.property
  have hU₁ : U₁ᴴ*U₁=1 := by
    unfold U₁
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc Uᴴ G.valᴴ,← Matrix.mul_assoc G.valᴴ,
      hG₁,Matrix.one_mul,hU]
  have hP₁ : U₁*U₁ᴴ+V*Vᴴ=1 := by
    calc
      _ = G.val*(U*Uᴴ+Q*Qᴴ)*G.valᴴ := by
        rw [← hG]
        simp only [U₁,Matrix.conjTranspose_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
      _ = 1 := by rw [hP,Matrix.mul_one,hG₂]
  rw [← ginibreRingSpecialRadialFactor_amplitude_gauge G hE hΛ,hG]
  exact det_ginibreRingScalarGrade_eq_closedScalarNormalized hL hδ hδ' a ha z x S Y U₁ hU₁ hP₁ hA

end NHBandPoisson
