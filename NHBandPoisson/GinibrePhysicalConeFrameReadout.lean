module

public import NHBandPoisson.GinibreFrameConeTransport
public import NHBandPoisson.GinibreFramePhysicalIncrements
public import NHBandPoisson.GinibreRingFrameModeReadout

/-! The cone chart readout is the actual anchored Gram field. Its
mean-mass normalization gives the site Grams of the physical frame. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "X" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))

theorem ginibreFrameClosedAnchoredReadout_gram (x : X) (i : J) :
    anchoredConeField (ginibreFrameClosedAnchoredReadout x) i =
      ginibreFrameAnchoredPrefix x i*(ginibreFrameAnchoredPrefix x i)ᴴ := by
  let y := (ginibreFrameSuccessiveClosure l (k+1) (ginibreFrameTangentFreeCoordinates x)).1
  have hPath (j : J) : ginibreFrameAnchoredPrefix x j=(ginibreFrameUnitPath l (1:Mˣ) y j).val :=
    ginibreFrameAnchoredPrefix_eq_unitPath x j
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · change (1:M)=_
    rw [hPath,ginibreFrameUnitPath_zero,Units.val_one,Matrix.conjTranspose_one,Matrix.one_mul]
  · change hermitianMatrixOfCoordinates (ginibreFrameHaarPath l (1:M) y j)=_
    have hR : ginibreFrameHaarPath l (1:M) y j=
        hermitianMatrixReadout (frameMassGram (ginibreFrameUnitPath l (1:Mˣ) y j.succ)) := by
      simpa only [Units.val_one] using ginibreFrameHaarPath_eq_unitPath l (1:Mˣ) y j
    rw [hR,
      hermitianMatrixOfCoordinates_readout _ (frameMassGram_posDef _).isHermitian,hPath]
    rfl

theorem ginibreRingFrameNormalScale_gram (l : ℕ) :
    ginibreRingFrameNormalScale l * star (ginibreRingFrameNormalScale l) =
      (((l+1:ℕ):ℝ)⁻¹:ℝ) := by
  unfold ginibreRingFrameNormalScale
  rw [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,← pow_two,inv_pow,Real.sq_sqrt (by positivity)]

theorem ginibreFramePhysicalAmplitude_site_gram (x : X) (i : J) :
    let A := anchoredConeField (ginibreFrameClosedAnchoredReadout x)
    let R := (ginibreFrameMassRoot l (ginibreFrameAnchoredPrefix x))⁻¹
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    (ginibreRingBlockRows V i)ᴴ*ginibreRingBlockRows V i =
      (((l+1:ℕ):ℝ)⁻¹:ℝ) • (R*A i*Rᴴ) := by
  intro A R V
  let H := ginibreFrameAnchoredPrefix x
  have hA : A=fun j ↦ H j*(H j)ᴴ := funext (ginibreFrameClosedAnchoredReadout_gram x)
  have hH : ginibreFramePhysicalPrefix x i=R*H i := rfl
  change (ginibreRingFrameNormalScale l • (ginibreFramePhysicalPrefix x i)ᴴ)ᴴ*
      (ginibreRingFrameNormalScale l • (ginibreFramePhysicalPrefix x i)ᴴ)=_
  rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_conjTranspose,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,mul_comm (star (ginibreRingFrameNormalScale l)) (ginibreRingFrameNormalScale l),
    ginibreRingFrameNormalScale_gram,hH,hA,Matrix.conjTranspose_mul]
  have hScalar (B : M) : (((l+1:ℕ):ℝ)⁻¹:ℝ) • B = ((((l+1:ℕ):ℝ)⁻¹:ℝ):ℂ) • B := by
    ext i j
    rfl
  rw [hScalar]
  simp only [Matrix.mul_assoc]

end NHBandPoisson
