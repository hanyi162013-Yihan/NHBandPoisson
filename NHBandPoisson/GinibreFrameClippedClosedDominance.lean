module

public import NHBandPoisson.GinibreFrameSuccessiveShiftEnergy
public import NHBandPoisson.GinibreFrameTangentQuarticTilt
public import NHBandPoisson.GinibreFrameClippedGradient
public import NHBandPoisson.GinibreCyclicShiftComparison

/-! The actual closed Gaussian energy absorbs the change in the clipped
positive-frame action with a quartic cost at the additive field. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

section

variable {k n : ℕ}
local notation "I" => Fin (n+1)
local notation "K" => GinibreHermitianComponent k
local notation "X" => HermitianMatrixCoordinates k
local notation "Z" => EuclideanSpace ℝ (I × K)

def ginibreFrameFieldCoordinates (x : I → X) : Z :=
  WithLp.toLp 2 fun p ↦ ginibreHermitianTangentComponent (x p.1) p.2

theorem measurable_ginibreFrameFieldCoordinates :
    Measurable (ginibreFrameFieldCoordinates (k:=k) (n:=n)) := by
  apply (MeasurableEquiv.toLp 2 ((I × K) → ℝ)).measurable.comp
  apply measurable_pi_iff.mpr
  intro p
  exact (ginibreHermitianTangentComponentLinear p.2).toContinuousLinearMap.continuous.measurable.comp
    (measurable_pi_apply p.1)

theorem ginibreFrameFieldCoordinates_tangent (x : K → RingIncrements (n+1)) :
    ginibreFrameFieldCoordinates (ginibrePositiveFrameTangentField x) =
      ginibreFrameTangentCoordinates x := by
  apply PiLp.ext
  intro p
  exact ginibreHermitianTangentComponent_tangentField x p.2 p.1

theorem ginibreFrameFieldCoordinates_add_constant (x : I → X) (c : X) :
    ginibreFrameFieldCoordinates (fun i ↦ x i+c) =
      ginibreFrameFieldCoordinates x + ginibreFrameFieldCoordinates (fun _ ↦ c) := by
  apply PiLp.ext
  intro p
  exact ginibreHermitianTangentComponent_add (x p.1) c p.2

theorem norm_ginibreFrameFieldCoordinates_constant_sq (c : X) :
    ‖ginibreFrameFieldCoordinates (n:=n) (fun _ ↦ c)‖^2 =
      (n+1:ℝ)*ginibreComplexFrobeniusSq (hermitianMatrixOfCoordinates c) := by
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  simp only [ginibreFrameFieldCoordinates,WithLp.ofLp_toLp,
    ← ginibreHermitianFrobeniusSq_eq_component,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

end

def ginibreFrameFieldClippedRemainder {k n : ℕ} (ε q : ℝ)
    (x : Fin (n+1) → HermitianMatrixCoordinates (k+1)) : ℝ :=
  ginibreAdjacentSum (finRotate (n+1))
    (ginibreFrameCoordinateRemainder q ∘ ginibreEuclideanClip ε) (ginibreFrameFieldCoordinates x)

theorem ginibreFrameFieldClippedRemainder_tangent {k n : ℕ} (ε q : ℝ)
    (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) :
    ginibreFrameFieldClippedRemainder ε q (ginibrePositiveFrameTangentField x) =
      ginibreFrameTangentClippedRemainder ε q x := by
  rw [ginibreFrameFieldClippedRemainder,ginibreFrameTangentClippedRemainder,
    ginibreFrameFieldCoordinates_tangent]

set_option maxHeartbeats 4000000 in
theorem exists_ginibreFrameClosedClippedAction_dominated_scaled
    {δ : ℝ} (hδ : 0<δ) (k : ℕ) (p : ℝ) :
    ∃ ε₀ D : ℝ, 0<ε₀ ∧ 0<D ∧
      ∀ {q ε : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ → ∀ {n : ℕ}
        (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)),
        let Y := ginibreFrameCloseCoordinates
          (ginibreFrameSuccessiveClosure n (k+1) (ginibreFrameTangentFreeCoordinates x)).1
        let X := ginibrePositiveFrameTangentField x
        ginibrePositiveFrameQuadratic q X + p*ginibreFrameFieldClippedRemainder ε q X -
          (ginibrePositiveFrameQuadratic q Y + p*ginibreFrameFieldClippedRemainder ε q Y) ≤
            D*ginibreFrameTangentClippedQuartic (2*ε) x := by
  obtain ⟨a,C₀,ha,hC₀,hGrad⟩ := exists_ginibreFrameCoordinateClippedGradient (k:=k)
  let C := (1+|p|)*C₀
  have hC : 0<C := by unfold C; positivity
  let d := (Fintype.card (Fin 2 × GinibreHermitianComponent (k+1)):ℝ)
  let r := Real.sqrt d
  let κ := δ/3
  let b := κ/(16*C*(1+r))
  let D := (C^2/κ)*(2*d)
  have hκ : 0<κ := by unfold κ; positivity
  have hd : 0<d := by unfold d; exact_mod_cast Fintype.card_pos
  have hr : 0≤r := Real.sqrt_nonneg _
  have hb : 0<b := by unfold b; positivity
  have hD : 0<D := by unfold D; positivity
  refine ⟨min a b,D,lt_min ha hb,hD,?_⟩
  intro q ε hq hq' hε hCut n x Y X
  let f := ginibreFrameCoordinateRemainder (k:=k) q ∘ ginibreEuclideanClip ε
  let e := finRotate (n+1)
  have hG := hGrad hq (hq'.trans (sub_le_self 1 hδ.le)) hε (hCut.trans (min_le_left _ _))
  have hf : ContDiff ℝ 1 f := hG.1
  have hF : ContDiff ℝ 1 (p • f) := hf.const_smul p
  have hGrad' z : ‖fderiv ℝ (p • f) z‖≤C*‖ginibreEuclideanClip ε z‖^2 := by
    rw [fderiv_const_smul (hf.differentiable (by norm_num) z),norm_smul,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (hG.2 z) (abs_nonneg p)).trans ?_
    unfold C
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  have hS : 4*C*(2*ε*r)≤κ/2 := by
    have h := mul_le_mul_of_nonneg_left (hCut.trans (min_le_right _ _)) (show 0≤8*C*r by positivity)
    have hEnd : 8*C*r*b≤κ/2 := by
      unfold b
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity : 0<16*C*(1+r))).mpr
      nlinarith only [mul_nonneg hC.le hκ.le]
    linarith only [h,hEnd]
  obtain ⟨c,_,hY,hEnergy⟩ := exists_ginibreFrameSuccessiveClosure_quadratic_eq q x
  change Y = _ at hY
  let z := ginibreFrameTangentCoordinates x
  let u := ginibreFrameFieldCoordinates (n:=n) (fun _ ↦ c)
  have hX : ginibreFrameFieldCoordinates X=z := ginibreFrameFieldCoordinates_tangent x
  have hY' : ginibreFrameFieldCoordinates Y=z+u := by
    rw [hY,ginibreFrameFieldCoordinates_add_constant,hX]
  have hE : κ*‖u‖^2 ≤ ginibrePositiveFrameQuadratic q Y - ginibrePositiveFrameQuadratic q X := by
    change ginibrePositiveFrameQuadratic q Y =
      ginibrePositiveFrameQuadratic q X + _ at hEnergy
    rw [hEnergy,add_sub_cancel_left]
    have he : κ≤(1-q)/3 := by unfold κ; linarith only [hq']
    unfold u
    rw [norm_ginibreFrameFieldCoordinates_constant_sq]
    have hF : 0≤ginibreComplexFrobeniusSq (hermitianMatrixOfCoordinates c) := by
      rw [ginibreHermitianFrobeniusSq_eq_component]
      positivity
    exact (mul_le_mul_of_nonneg_right he (mul_nonneg (by positivity) hF)).trans_eq (by push_cast; ring)
  have h := ginibreAdjacentSum_shift_sub_quadratic_le e hF hε hC.le hκ hGrad' hS z u
  have hScale (v : EuclideanSpace ℝ (Fin (n+1) × GinibreHermitianComponent (k+1))) :
      ginibreAdjacentSum e (p • f) v=p*ginibreAdjacentSum e f v := by
    unfold ginibreAdjacentSum
    rw [Finset.mul_sum]
    rfl
  rw [hScale,hScale] at h
  unfold ginibreFrameFieldClippedRemainder
  rw [hX,hY']
  change ginibrePositiveFrameQuadratic q X + p*ginibreAdjacentSum e f z -
    (ginibrePositiveFrameQuadratic q Y + p*ginibreAdjacentSum e f (z+u)) ≤ _
  change _ ≤ D*ginibreFrameTangentClippedQuartic (2*ε) x at h
  linarith only [h,hE]

theorem exists_ginibreFrameClosedClippedAction_dominated
    {δ : ℝ} (hδ : 0<δ) (k : ℕ) :
    ∃ ε₀ D : ℝ, 0<ε₀ ∧ 0<D ∧
      ∀ {q ε : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ → ∀ {n : ℕ}
        (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)),
        let Y := ginibreFrameCloseCoordinates
          (ginibreFrameSuccessiveClosure n (k+1) (ginibreFrameTangentFreeCoordinates x)).1
        let X := ginibrePositiveFrameTangentField x
        ginibrePositiveFrameQuadratic q X + ginibreFrameFieldClippedRemainder ε q X -
          (ginibrePositiveFrameQuadratic q Y + ginibreFrameFieldClippedRemainder ε q Y) ≤
            D*ginibreFrameTangentClippedQuartic (2*ε) x := by
  simpa only [one_mul] using exists_ginibreFrameClosedClippedAction_dominated_scaled hδ k 1

end NHBandPoisson
