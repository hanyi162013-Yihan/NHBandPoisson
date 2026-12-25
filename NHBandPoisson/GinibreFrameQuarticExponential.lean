module

public import NHBandPoisson.GinibreFrameClosedQuartic
public import NHBandPoisson.GinibreFrameSmoothLikelihoodAgreement

/-! The positive-frame likelihood on the clipping box absorbs a
quartic exponential using half of the constant-shift quadratic cost. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem exists_ginibreFrameClosedQuartic_tilt_dominated
    {δ : ℝ} (hδ : 0<δ) (k : ℕ) {A : ℝ} (hA : 0≤A) :
    ∃ ε₀ D : ℝ, 0<ε₀ ∧ 0<D ∧
      ∀ {q ε : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ → ∀ {n : ℕ}
        (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)),
        x ∈ ginibreFrameClippingBox ε →
        let Y := ginibreFrameClosedTangentField x
        let X := ginibrePositiveFrameTangentField x
        (-(ginibrePositiveFrameQuadratic q Y + ginibreFrameFieldClippedRemainder ε q Y -
          ginibrePositiveFrameQuadratic q X) + A*ginibreFrameFieldQuartic Y ≤
          -ginibreFrameTangentClippedRemainder ε q x + D*ginibreFrameTangentClippedQuartic ε x) := by
  obtain ⟨a,B,ha,hB,hDom⟩ := exists_ginibreFrameClosedClippedAction_dominated_scaled hδ k 2
  let d := (Fintype.card (GinibreHermitianComponent (k+1)):ℝ)
  let b := δ/(24*(1+A)*(1+d))
  have hd : 0≤d := by unfold d; positivity
  have hb : 0<b := by unfold b; positivity
  refine ⟨min a (Real.sqrt b),2*B+16*A*d,lt_min ha (Real.sqrt_pos.2 hb),by positivity,?_⟩
  intro q ε hq hBulk hε hCut n x hx Y X
  let L := (n+1:ℝ)
  let s := ginibreFrameClosedTangentShiftSize x
  let G := ginibreFrameTangentClippedQuartic ε x
  have hCut₂ : ε^2≤b :=
    (pow_le_pow_left₀ hε.le (hCut.trans (min_le_right _ _)) 2).trans_eq (Real.sq_sqrt hb.le)
  have hSmall : 4*A*d*ε^2≤δ/6 := calc
    _ ≤ 4*(1+A)*(1+d)*ε^2 := by gcongr <;> linarith
    _ ≤ 4*(1+A)*(1+d)*b := mul_le_mul_of_nonneg_left hCut₂ (by positivity)
    _ = _ := by
      unfold b
      field_simp
      ring
  have hD := hDom hq hBulk hε (hCut.trans (min_le_left _ _)) x
  change ginibrePositiveFrameQuadratic q X+2*ginibreFrameFieldClippedRemainder ε q X -
    (ginibrePositiveFrameQuadratic q Y+2*ginibreFrameFieldClippedRemainder ε q Y) ≤ _ at hD
  have hG := ginibreFrameTangentClippedQuartic_double_le ε x
  have hD' := hD.trans (mul_le_mul_of_nonneg_left hG hB.le)
  rw [ginibreFrameFieldClippedRemainder_tangent] at hD'
  have hE : ginibrePositiveFrameQuadratic q Y-ginibrePositiveFrameQuadratic q X =
      ((1-q)/3)*L*s^2 := ginibreFrameClosedTangentField_quadratic_shift q x
  have hQuartic := mul_le_mul_of_nonneg_left (ginibreFrameClosedQuartic_le x hx) hA
  change A*ginibreFrameFieldQuartic Y≤A*(d*(16*G+4*ε^2*L*s^2)) at hQuartic
  have hAbsorb : 4*A*d*ε^2*(L*s^2)≤((1-q)/6)*(L*s^2) :=
    mul_le_mul_of_nonneg_right (hSmall.trans (by linarith)) (by unfold L; positivity)
  change -(ginibrePositiveFrameQuadratic q Y+ginibreFrameFieldClippedRemainder ε q Y-
    ginibrePositiveFrameQuadratic q X)+A*ginibreFrameFieldQuartic Y ≤
      -ginibreFrameTangentClippedRemainder ε q x+(2*B+16*A*d)*G
  nlinarith only [hD',hE,hQuartic,hAbsorb]

set_option maxHeartbeats 5000000 in
theorem exists_lintegral_ginibreFrameClosedQuartic_exp_le
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) {A : ℝ} (hA : 0≤A) :
    ∃ ε₀ C : ℝ, 0<ε₀ ∧ 0<C ∧
      ∀ {n : ℕ}, 3≤n+1 → ∀ {q : ℝ} {W : ℕ} {ε : ℝ},
        0≤q → q≤1-δ → 0<W → 0<ε → ε≤ε₀ → ((n+1:ℝ)/W)≤1 →
        let μ := ginibrePositiveFrameTangentGaussian (k+1) n q W
        (∫⁻ x in ginibreFrameClippingBox (k:=k) (n:=n) ε,
          ginibreFrameClosedLikelihood W q (ginibreFrameTangentFreeCoordinates x) *
            ENNReal.ofReal (Real.exp (A*W*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x))) ∂μ) ≤
          ENNReal.ofReal C := by
  obtain ⟨a,D,ha,hD,hDom⟩ := exists_ginibreFrameClosedQuartic_tilt_dominated hδ k hA
  obtain ⟨J,hJ,hJac⟩ := exists_integral_pow_ginibreFrameJacobianTangent_le hδ hδ' k 2
  let B := 2+2*D
  have hB : 0≤B := by unfold B; positivity
  obtain ⟨b,T,hb,hT,hTilt⟩ := exists_integral_exp_ginibreFrameTangentCubicQuartic_bounds hδ hδ' k hB
  let C := Real.sqrt J * Real.sqrt (Real.exp (T*(2+2*D)))
  refine ⟨min a b,C,lt_min ha hb,by unfold C; positivity,?_⟩
  intro n hn q W ε hq hBulk hW hε hCut hh μ
  let U := GinibreHermitianComponent (k+1) → RingIncrements (n+1)
  let F := ginibreFrameTangentClippedRemainder (k:=k) (n:=n) ε q
  let G := ginibreFrameTangentClippedQuartic (k:=k+1) (n:=n) ε
  let f (x : U) := ginibreFrameDiagonalJacobian (ginibreFrameTangentFreeCoordinates x)
  let g (x : U) := Real.exp (-(W:ℝ)*F x+D*W*G x)
  have hW' : 0<(W:ℝ) := by exact_mod_cast hW
  have hCut' := hCut.trans (min_le_right _ _)
  have hD' : D≤B := by unfold B; linarith
  have hG₁ := hTilt hn hq hBulk hW' hε hCut' (s:=(-1)) (t:=D)
    (by rw [abs_neg,abs_one]; unfold B; linarith) hD.le hD'
  have hG₂ := hTilt hn hq hBulk hW' hε hCut' (s:=(-2)) (t:=2*D)
    (by rw [abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]; unfold B; linarith)
    (by positivity) (by unfold B; linarith)
  have hI : Integrable g μ := by
    simpa only [g,F,G,neg_mul,one_mul] using hG₁.1
  have hSq (x : U) : (g x)^2=Real.exp ((-2)*W*F x+(2*D)*W*G x) := by
    unfold g
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have hfM : Measurable f := measurable_ginibreFrameDiagonalJacobian.comp
    measurable_ginibreFrameTangentFreeCoordinates
  have hJ₂ := hJac (n:=n) hq hBulk hW' hh
  have hf : MemLp f 2 μ := (memLp_two_iff_integrable_sq hfM.aestronglyMeasurable).mpr hJ₂.1
  have hg : MemLp g 2 μ := (memLp_two_iff_integrable_sq hI.aestronglyMeasurable).mpr (by
    simp_rw [hSq]
    exact hG₂.1)
  have hfg : Integrable (fun x ↦ f x*g x) μ := hf.integrable_mul hg
  have hf₀ (x : U) : 0≤f x := (ginibreFrameDiagonalJacobian_pos _).le
  have hg₀ (x : U) : 0≤g x := Real.exp_nonneg _
  have hMean : (∫ x, f x*g x ∂μ)≤C := by
    have h := integral_mul_norm_le_sqrt_integral_sq hf hg
    simp_rw [fun x ↦ Real.norm_of_nonneg (hf₀ x),fun x ↦ Real.norm_of_nonneg (hg₀ x),hSq] at h
    apply h.trans
    apply mul_le_mul (Real.sqrt_le_sqrt hJ₂.2) _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    apply Real.sqrt_le_sqrt
    refine hG₂.2.trans (Real.exp_le_exp.mpr ?_)
    have h₀ : 0≤T*(2+2*D) := by positivity
    rw [mul_div_assoc,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (mul_le_mul_of_nonneg_left hh h₀).trans_eq (mul_one _)
  have hPoint (x : U) (hx : x∈ginibreFrameClippingBox ε) :
      ginibreFrameClosedLikelihood W q (ginibreFrameTangentFreeCoordinates x) *
        ENNReal.ofReal (Real.exp (A*W*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x))) ≤
          ENNReal.ofReal (f x*g x) := by
    rw [ginibreFrameClosedLikelihood_eq_smooth_of_box W x hx,
      ← ENNReal.ofReal_mul (ginibreFrameSmoothClosedLikelihood_pos _ _ _ _).le]
    apply ENNReal.ofReal_le_ofReal
    unfold ginibreFrameSmoothClosedLikelihood
    rw [mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (hf₀ x)
    have h := mul_le_mul_of_nonneg_left (hDom hq hBulk hε (hCut.trans (min_le_left _ _)) x hx) hW'.le
    unfold F G
    nlinarith only [h]
  refine (setLIntegral_mono' (measurableSet_ginibreFrameClippingBox ε) hPoint).trans ?_
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hfg (ae_of_all _ fun x ↦ mul_nonneg (hf₀ x) (hg₀ x))]
  exact ENNReal.ofReal_le_ofReal hMean

end NHBandPoisson
