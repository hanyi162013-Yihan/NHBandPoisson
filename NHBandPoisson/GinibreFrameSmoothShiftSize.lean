module

public import NHBandPoisson.GinibreFrameSmoothLikelihoodMean
public import NHBandPoisson.GinibreFrameTangentEighthMoment

/-! The absolute logarithmic shift is controlled by the fourth moment
of the constant shear and the eighth moment of the tangent field. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

section

variable {k n : ℕ}
local notation "U" => (GinibreHermitianComponent (k+1) → RingIncrements (n+1))
local notation "X" => HermitianMatrixCoordinates (k+1)

def ginibreFrameClosedTangentShift (x : U) : X :=
  ginibreFrameClosedTangentField x 0-ginibrePositiveFrameTangentField x 0

def ginibreFrameClosedTangentShiftSize (x : U) : ℝ :=
  ‖ginibreFrameFieldCoordinates (n:=0) (fun _ ↦ ginibreFrameClosedTangentShift x)‖

theorem ginibreFrameClosedTangentShiftSize_nonneg (x : U) :
    0≤ginibreFrameClosedTangentShiftSize x := norm_nonneg _

theorem ginibreFrameClosedTangentShiftSize_sq (x : U) :
    ginibreFrameClosedTangentShiftSize x^2 =
      ginibreComplexFrobeniusSq (hermitianMatrixOfCoordinates (ginibreFrameClosedTangentShift x)) := by
  unfold ginibreFrameClosedTangentShiftSize
  rw [norm_ginibreFrameFieldCoordinates_constant_sq]
  norm_num

theorem ginibreFrameClosedTangentField_eq_shift (x : U) :
    ginibreFrameClosedTangentField x =
      fun i ↦ ginibrePositiveFrameTangentField x i+ginibreFrameClosedTangentShift x := by
  obtain ⟨c,_,hc,_⟩ := exists_ginibreFrameSuccessiveClosure_quadratic_eq 0 x
  change ginibreFrameClosedTangentField x = _ at hc
  have he : ginibreFrameClosedTangentShift x = c := by
    unfold ginibreFrameClosedTangentShift
    rw [hc,add_sub_cancel_left]
  rw [he,hc]

theorem ginibreFrameClosedTangentField_quadratic_shift (q : ℝ) (x : U) :
    ginibrePositiveFrameQuadratic q (ginibreFrameClosedTangentField x) -
      ginibrePositiveFrameQuadratic q (ginibrePositiveFrameTangentField x) =
        ((1-q)/3)*(n+1:ℝ)*ginibreFrameClosedTangentShiftSize x^2 := by
  rw [ginibreFrameClosedTangentField_eq_shift,ginibrePositiveFrameQuadratic_tangentField_add_constant,
    add_sub_cancel_left,ginibreFrameClosedTangentShiftSize_sq,Nat.cast_add,Nat.cast_one]

theorem measurable_ginibrePositiveFrameTangentField :
    Measurable (ginibrePositiveFrameTangentField (k:=k+1) (n:=n)) := by
  have he : ginibreFrameAdditiveCloseCoordinates ∘ ginibreFrameTangentFreeCoordinates (k:=k+1) (n:=n) =
      ginibrePositiveFrameTangentField := funext ginibreFrameAdditiveCloseCoordinates_tangent
  rw [← he]
  exact continuous_ginibreFrameAdditiveCloseCoordinates.measurable.comp measurable_ginibreFrameTangentFreeCoordinates

theorem measurable_ginibreFrameClosedTangentShiftSize :
    Measurable (ginibreFrameClosedTangentShiftSize (k:=k) (n:=n)) := by
  let X₀ := ginibrePositiveFrameTangentField (k:=k+1) (n:=n)
  let Y := ginibreFrameClosedTangentField (k:=k) (n:=n)
  have hX : Measurable X₀ := measurable_ginibrePositiveFrameTangentField
  have hY : Measurable Y := measurable_ginibreFrameClosedTangentField
  have hx : Measurable (fun x : U ↦ X₀ x 0) := (measurable_pi_apply 0).comp hX
  have hy : Measurable (fun x : U ↦ Y x 0) := (measurable_pi_apply 0).comp hY
  have h : Measurable (fun x : U ↦ (fun _ : Fin (0+1) ↦ ginibreFrameClosedTangentShift x)) :=
    measurable_pi_iff.mpr fun _ ↦ hy.sub hx
  exact continuous_norm.measurable.comp (measurable_ginibreFrameFieldCoordinates.comp h)

private theorem norm_adjacentConstantField_sq (x : U) (i : Fin (n+1)) :
    ‖ginibreAdjacentCoordinateMap (finRotate (n+1)) i
        (ginibreFrameFieldCoordinates (n:=n) (fun _ ↦ ginibreFrameClosedTangentShift x))‖^2 =
      2*ginibreFrameClosedTangentShiftSize x^2 := by
  have h (a : Fin 2) (b : GinibreHermitianComponent (k+1)) :
      (ginibreAdjacentCoordinateIndex (finRotate (n+1)) i (a,b)).2=b := by
    unfold ginibreAdjacentCoordinateIndex
    split <;> rfl
  rw [ginibreFrameClosedTangentShiftSize_sq,EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  simp only [ginibreAdjacentCoordinateMap,gaussianCoordinateMap_apply,ginibreFrameFieldCoordinates,h,
    ← ginibreHermitianFrobeniusSq_eq_component,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat]

theorem measurable_ginibreFrameSmoothLikelihoodShiftLog {ε q : ℝ} (W : ℝ)
    (hF : ContDiff ℝ 1 (ginibreFrameCoordinateRemainder (k:=k) q ∘ ginibreEuclideanClip ε)) :
    Measurable (ginibreFrameSmoothLikelihoodShiftLog (k:=k) (n:=n) ε q W) := by
  let Y := ginibreFrameClosedTangentField (k:=k) (n:=n)
  let X₀ := ginibrePositiveFrameTangentField (k:=k+1) (n:=n)
  have hY : Measurable Y := measurable_ginibreFrameClosedTangentField
  have hX : Measurable X₀ := measurable_ginibrePositiveFrameTangentField
  have hQ := (continuous_ginibrePositiveFrameQuadratic (k:=k+1) (n:=n) q).measurable
  have hR : Measurable (ginibreFrameFieldClippedRemainder (k:=k) (n:=n) ε q) :=
    (contDiff_ginibreAdjacentSum (finRotate (n+1)) hF).continuous.measurable.comp
      measurable_ginibreFrameFieldCoordinates
  have hRem : Measurable (ginibreFrameTangentClippedRemainder (k:=k) (n:=n) ε q) :=
    (contDiff_ginibreAdjacentSum (finRotate (n+1)) hF).continuous.measurable.comp
      measurable_ginibreFrameTangentCoordinates
  exact ((((hQ.comp hY).add (hR.comp hY)).sub (hQ.comp hX)).sub hRem).const_mul (-W)

end

set_option maxHeartbeats 5500000 in
theorem exists_ginibreFrameSmoothLikelihoodShiftLog_abs_le (k : ℕ) :
    ∃ ε₀ C : ℝ, 0<ε₀ ∧ 0<C ∧
      ∀ {q W ε : ℝ}, 0≤q → q≤1 → 0<W → 0<ε → ε≤ε₀ →
        ∀ {n : ℕ} (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)),
        let c := ginibreFrameClosedTangentShiftSize x
        |ginibreFrameSmoothLikelihoodShiftLog ε q W x| ≤
          C*W*((n+1:ℝ)*c^2+c*‖ginibreFrameTangentCoordinates x‖^2) := by
  obtain ⟨a,C,ha,hC,hGrad⟩ := exists_ginibreFrameCoordinateClippedGradient (k:=k)
  let d := Real.sqrt (Fintype.card (Fin 2 × GinibreHermitianComponent (k+1)):ℝ)
  let B := 1+4*C+8*C*a*d
  refine ⟨a,B,ha,by unfold B; positivity,?_⟩
  intro q W ε hq hq' hW hε hCut n x c
  let f := ginibreFrameCoordinateRemainder (k:=k) q ∘ ginibreEuclideanClip ε
  let e := finRotate (n+1)
  let X := ginibrePositiveFrameTangentField x
  let Y := ginibreFrameClosedTangentField x
  let u := ginibreFrameFieldCoordinates (n:=n) (fun _ ↦ ginibreFrameClosedTangentShift x)
  let z := ginibreFrameTangentCoordinates x
  have hC₀ : 0≤c := ginibreFrameClosedTangentShiftSize_nonneg x
  have hX : ginibreFrameFieldCoordinates X = z := ginibreFrameFieldCoordinates_tangent x
  have hY : ginibreFrameFieldCoordinates Y = z+u := by
    unfold Y
    rw [ginibreFrameClosedTangentField_eq_shift,ginibreFrameFieldCoordinates_add_constant,hX]
  have hu : ‖u‖^2=(n+1:ℝ)*c^2 := by
    unfold u c
    rw [norm_ginibreFrameFieldCoordinates_constant_sq,ginibreFrameClosedTangentShiftSize_sq]
  have hNorm (i : Fin (n+1)) : ‖ginibreAdjacentCoordinateMap e i u‖≤2*c := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    change ‖ginibreAdjacentCoordinateMap e i u‖^2≤_
    rw [norm_adjacentConstantField_sq x i,mul_pow]
    nlinarith only [sq_nonneg c]
  let L := EuclideanSpace ℝ (Fin 2 × GinibreHermitianComponent (k+1))
  have hClip (w : L) : ‖ginibreEuclideanClip ε w‖≤‖w‖ := by
    have h0 : ginibreEuclideanClip ε (0:L)=0 :=
      ginibreEuclideanClip_eq (by intro i; simp [hε.le])
    have h := (lipschitzWith_ginibreEuclideanClip hε).dist_le_mul w 0
    rw [h0,NNReal.coe_one,one_mul,dist_zero_right,dist_zero_right] at h
    exact h
  obtain ⟨hF,hF'⟩ := hGrad hq hq' hε hCut
  have hs := ginibreAdjacentSum_shift_abs_le e hF hε hC.le hF' z u
  have hSum : (∑ i, ‖ginibreAdjacentCoordinateMap e i u‖ *
      ‖ginibreEuclideanClip ε (ginibreAdjacentCoordinateMap e i z)‖^2)≤4*c*‖z‖^2 := by
    calc
      _ ≤ ∑ i, (2*c)*‖ginibreAdjacentCoordinateMap e i z‖^2 := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul (hNorm i) (pow_le_pow_left₀ (norm_nonneg _) (hClip _) 2)
          (sq_nonneg _) (by positivity)
      _ = _ := by rw [← Finset.mul_sum,sum_ginibreAdjacentCoordinateMap_norm_sq]; ring
  have hQ : ginibrePositiveFrameQuadratic q Y-ginibrePositiveFrameQuadratic q X =
      ((1-q)/3)*(n+1:ℝ)*c^2 := ginibreFrameClosedTangentField_quadratic_shift q x
  have hQ₀ : 0≤(1-q)/3 := by linarith
  have hQ₁ : (1-q)/3≤1 := by linarith
  have hQabs : |ginibrePositiveFrameQuadratic q Y-ginibrePositiveFrameQuadratic q X|≤(n+1:ℝ)*c^2 := by
    rw [hQ,abs_of_nonneg (by positivity)]
    have h := mul_le_mul_of_nonneg_right hQ₁ (by positivity : 0≤(n+1:ℝ))
    exact (mul_le_mul_of_nonneg_right h (sq_nonneg c)).trans_eq (by ring)
  have hRem : |ginibreFrameFieldClippedRemainder ε q Y - ginibreFrameTangentClippedRemainder ε q x|≤
      4*C*c*‖z‖^2+8*C*a*d*((n+1:ℝ)*c^2) := by
    rw [← ginibreFrameFieldClippedRemainder_tangent]
    unfold ginibreFrameFieldClippedRemainder
    rw [hY,hX]
    refine hs.trans ?_
    rw [hu]
    have h := mul_le_mul_of_nonneg_left hCut (show 0≤8*C*d*((n+1:ℝ)*c^2) by positivity)
    have h' := mul_le_mul_of_nonneg_left hSum hC.le
    unfold d at h
    unfold d
    nlinarith only [h,h']
  have hShift :
      ginibreFrameSmoothLikelihoodShiftLog ε q W x =
        -W*((ginibrePositiveFrameQuadratic q Y-ginibrePositiveFrameQuadratic q X)+
          (ginibreFrameFieldClippedRemainder ε q Y-ginibreFrameTangentClippedRemainder ε q x)) := by
    unfold ginibreFrameSmoothLikelihoodShiftLog Y X
    ring
  rw [hShift,abs_mul,abs_neg,abs_of_pos hW]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hQabs hRem)) hW.le).trans ?_
  have hd : 0≤d := Real.sqrt_nonneg _
  unfold B
  nlinarith only [mul_nonneg hW.le (mul_nonneg (by positivity : 0≤4*C) (by positivity : 0≤(n+1:ℝ)*c^2)),
    mul_nonneg hW.le (mul_nonneg (by positivity : 0≤1+8*C*a*d) (by positivity : 0≤c*‖z‖^2))]

end NHBandPoisson
