module

public import NHBandPoisson.GinibreRingPhysicalSchurCost
public import NHBandPoisson.GinibreRingClosedFrameEnergy
public import NHBandPoisson.GinibreTriangularGradeZero

/-! On the closed physical frame, the mixed scalar-source cost is
controlled by the scaled frame quartic and can be absorbed into the
triangular Gaussian. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "X" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))

def ginibreRingPhysicalSchurCost (x : X) (T : M) : ℝ :=
  let H := ginibreFramePhysicalPrefix x
  ginibreSchurFrameCost (ginibreFrameSiteMass H) (ginibreFrameSmoothedMass (finRotate (l+1)) H) T

theorem ginibreRingPhysicalSchurCost_nonneg (x : X) (T : M) :
    0≤ginibreRingPhysicalSchurCost x T :=
  ginibreSchurFrameCost_nonneg_of_heights _ (ginibreFramePhysicalPrefix_isUnit_det x) T

theorem ginibreRingPhysicalSchurCost_eq_flagMeanCost (hL : 3≤l+1) (x : X) (T : M) :
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    ginibreRingPhysicalSchurCost x T=
      ginibreFlagMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V T :=
  (ginibreFlagMeanCost_eq_schurFrameCost_of_heights hL _ (ginibreFramePhysicalPrefix_isUnit_det x)
    (ginibreRingFrameNormalScale_ne_zero l) T).symm

def ginibreRingPhysicalSchurMixedError (a : ℂ) (x : X) (T : M) : ℝ :=
  ginibreRingPhysicalSchurCost x (a • (1:M)+T)-
    (‖a‖^2*ginibreRingPhysicalSchurCost x 1+
      2*((((l+1:ℕ):ℂ))*a*star T.trace).re+ginibreRingPhysicalSchurCost x T)

set_option maxHeartbeats 3500000 in
theorem exists_abs_ginibreRingPhysicalSchurMixedError_le (k : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ {l : ℕ} (x : GinibreHermitianComponent (k+1) → RingIncrements (l+1))
      (a : ℂ) (T : Matrix (Fin (k+1)) (Fin (k+1)) ℂ), ‖a‖≤1 →
      (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤1/160) →
      |ginibreRingPhysicalSchurMixedError a x T|≤
        C*Real.sqrt (ginibreRingPhysicalSchurCost x T)*
          Real.sqrt (ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)) := by
  let C := 6*(16*(k+1:ℝ))^2*Real.sqrt 2*64
  refine ⟨C,by unfold C; positivity,?_⟩
  intro l x a T ha hx
  let f := ginibreFrameClosedTangentField x
  let s (i : Fin (l+1)) := ginibreFrameCoordinateSize (f i)
  let e := finRotate (l+1)
  let H (i : Fin (l+1)) := ((Matrix.isUnit_iff_isUnit_det _).mpr (ginibreFramePhysicalPrefix_isUnit_det x i)).unit
  let ε (i : Fin (l+1)) := 8*s i
  have hH (i : Fin (l+1)) : (H i).val=ginibreFramePhysicalPrefix x i := IsUnit.unit_spec _
  have hε (i : Fin (l+1)) : 0≤ε i := mul_nonneg (by norm_num) (ginibreFrameCoordinateSize_nonneg _)
  have hSmall (i : Fin (l+1)) : ε i≤1/20 := by
    have hs := hx i
    unfold ε s
    linarith only [hs]
  have hTri (i : Fin (l+1)) := norm_ginibreFrameTriangular_and_inv_sub_one_le_size (f i) ((hx i).trans (by norm_num))
  have hInc (i : Fin (l+1)) : (frameMassIncrement e H i).val=ginibreFrameTriangular (f i) := by
    rw [frameMassIncrement,Units.val_mul,Matrix.coe_units_inv,hH,hH]
    exact (ginibreFramePhysicalPrefix_relative_fields x i).2
  have hForward (i : Fin (l+1)) : ‖(frameMassIncrement e H i).val-1‖≤ε i := by
    rw [hInc]
    exact (hTri i).1.trans (mul_le_mul_of_nonneg_right (by norm_num) (ginibreFrameCoordinateSize_nonneg _))
  have hBack (i : Fin (l+1)) : ‖((frameMassIncrement e H i)⁻¹ : (Matrix (Fin (k+1)) (Fin (k+1)) ℂ)ˣ).val-1‖≤ε i := by
    rw [Matrix.coe_units_inv,hInc]
    exact (hTri i).2
  have hm := abs_ginibreSchurFrameCost_scalar_error_le_of_small_increments e H ε T a hε hSmall hForward hBack
  have hs4 (i : Fin (l+1)) : (s i)^4=(ginibreComplexFrobeniusSq (hermitianMatrixOfCoordinates (f i)))^2 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,ginibreFrameCoordinateSize_sq]
  have hQ : (∑ i, (ε i)^4)=64^2*ginibreFrameFieldQuartic f := by
    unfold ε ginibreFrameFieldQuartic
    simp only [mul_pow,hs4,← Finset.mul_sum]
    norm_num
  have hQ₀ : 0≤ginibreFrameFieldQuartic f := ginibreFrameFieldQuartic_nonneg _
  have hsqrt : Real.sqrt (∑ i, (ε i)^4)=64*Real.sqrt (ginibreFrameFieldQuartic f) := by
    rw [hQ,Real.sqrt_mul (by positivity),Real.sqrt_sq (by norm_num : 0≤(64:ℝ))]
  have hMass : (frameMassGram ∘ H)=ginibreFrameSiteMass (ginibreFramePhysicalPrefix x) := by
    funext i
    simp only [Function.comp_apply,frameMassGram,ginibreFrameSiteMass,hH]
  have hS : frameMassThreePointAverage e (ginibreFrameSiteMass (ginibreFramePhysicalPrefix x))=
      ginibreFrameSmoothedMass e (ginibreFramePhysicalPrefix x) := rfl
  dsimp only at hm
  rw [hMass,hS,hsqrt] at hm
  simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at hm
  have hX := ginibreRingPhysicalSchurCost_nonneg x T
  have hm' : |ginibreRingPhysicalSchurMixedError a x T|≤
      (6*‖a‖*(16*(k+1:ℝ))^2)*Real.sqrt (ginibreRingPhysicalSchurCost x T/(1/2))*
        (64*Real.sqrt (ginibreFrameFieldQuartic f)) := by
    simpa only [ginibreRingPhysicalSchurMixedError,ginibreRingPhysicalSchurCost,e,
      Nat.cast_add,Nat.cast_one] using hm
  refine hm'.trans ?_
  rw [show ginibreRingPhysicalSchurCost x T/(1/2)=2*ginibreRingPhysicalSchurCost x T by ring,
    Real.sqrt_mul (by norm_num : 0≤(2:ℝ))]
  calc
    _ ≤ (6*(1:ℝ)*(16*(k+1:ℝ))^2)*(Real.sqrt 2*Real.sqrt (ginibreRingPhysicalSchurCost x T))*
          (64*Real.sqrt (ginibreFrameFieldQuartic f)) := by gcongr
    _ = _ := by unfold C; ring

end NHBandPoisson
