module

public import NHBandPoisson.GinibreRingPhysicalJacobi
public import NHBandPoisson.GinibrePhysicalResidualCompression

/-! The circle prefactor in Fourier units is bounded by the normalized
Jacobian and extensive determinant, uniformly in the ring length. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "P" => F×F
local notation "A" => (P×Fin l)⊕P
local notation "Sample" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))

set_option maxHeartbeats 3200000 in
theorem ginibrePhysicalResidual_circle_prefactor_le
    {δ : ℝ} (hδ : 0<δ) (a : ℂ) (ha : δ≤1-‖a‖^2)
    (x : Sample) (R : J → M) (Y : J → ComplexUnitary F)
    (Q Z : Matrix A (P×Fin l) ℂ) (W : Matrix P P ℂ) :
    let H := ginibreFrameTensorPhysicalPrefix x
    let S := ginibreCycleFrameAdjoint l H
    let v : Matrix A P ℂ := ginibreCycleNormalColumns l
    Matrix.fromCols Q (S*v)∈Matrix.unitaryGroup A ℂ →
    Matrix.fromCols Z (S⁻¹ᴴ*v*W)∈Matrix.unitaryGroup A ℂ →
    let D := S*ginibreFlavoredCycleDifference l*S⁻¹
    let G := ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward x) (ginibrePhysicalFrameForward x) R Y a
    let G₀ := ginibreRingGaugedAugmentedFlat l (k+1) a
    let Δ := (ginibreTangentFourierDeterminant l (‖a‖^2):ℂ)^(Fintype.card P)
    ‖(Zᴴ*D*Q).det‖^2*‖G.det‖ / ‖Δ‖ ≤
      ‖(ginibreFramePhysicalJacobian x)^(k+1)‖*‖G.det/G₀.det‖ := by
  intro H S v hQ hZ D G G₀ Δ
  let d := Fintype.card P
  let b₀ := ((3/2:ℂ)*(((1-‖a‖^2:ℝ):ℂ)⁻¹))^d
  let m := (((l+1:ℕ):ℝ))^(2*d)
  let j := (ginibreFramePhysicalJacobian x)^(k+1)
  have hJ := ginibreCycleEdgeCompressionJacobian l H (ginibreFrameTensorPhysicalPrefix_isUnit x) Q Z W hQ hZ
  change (‖(Zᴴ*D*Q).det‖^2:ℂ)=((l+1:ℕ):ℂ)^(2*d)*(ginibreCycleInverseMassMean l H).det at hJ
  rw [ginibreFrameTensorPhysicalPrefix_inverseMean_det x] at hJ
  have hJn : ‖(Zᴴ*D*Q).det‖^2=m*‖j‖ := by
    have h := congrArg (fun t : ℂ ↦ ‖t‖) hJ
    simpa only [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      Complex.norm_natCast,m,j] using h
  have hCal := ginibreFlatScalarJacobi_calibration l (k+1) a (sub_pos.mp (hδ.trans_le ha))
  change ((l+1:ℕ):ℂ)^(2*d)*G₀.det*b₀=Δ at hCal
  have hΔ : ‖Δ‖=m*‖G₀.det‖*‖b₀‖ := by
    rw [← hCal,norm_mul,norm_mul,norm_pow,Complex.norm_natCast]
  have hb₀ : 1≤‖b₀‖ := by
    have h := one_le_norm_det_ginibreFlatJacobiTensorNormals (l:=l) (X:=P) a hδ ha
    have hd := det_ginibreFlatJacobiTensorNormals (l:=l) (X:=P) a hδ ha
    dsimp only at h hd
    rwa [hd] at h
  have hG₀ : ‖G₀.det‖≠0 := norm_ne_zero_iff.mpr
    ((isUnit_det_and_l2_norm_ginibreRingGaugedAugmentedFlat (l:=l) (k:=k+1) a hδ ha).1).ne_zero
  have hm : m≠0 := by unfold m; positivity
  rw [hJn,hΔ,norm_div]
  calc
    _ = (‖j‖*(‖G.det‖/‖G₀.det‖))/‖b₀‖ := by
      field_simp [hm,hG₀,(zero_lt_one.trans_le hb₀).ne']
    _ ≤ _ := div_le_self (by positivity) hb₀

end NHBandPoisson
