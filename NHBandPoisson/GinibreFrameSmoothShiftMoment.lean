module

public import NHBandPoisson.GinibreFrameSmoothShiftSize

/-! An order-W⁻⁴ fourth shear moment gives the order-L/W
quadratic-mean logarithmic action error. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

set_option maxHeartbeats 6200000 in
theorem exists_ginibreFrameSmoothLikelihoodShiftLog_sq_le
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) {A : ℝ} (hA : 0≤A) :
    ∃ ε₀ C : ℝ, 0<ε₀ ∧ 0<C ∧
      ∀ {q W ε : ℝ}, 0≤q → q≤1-δ → 0<W → 0<ε → ε≤ε₀ → ∀ n : ℕ,
        let μ := ginibrePositiveFrameTangentGaussian (k+1) n q W
        let c := ginibreFrameClosedTangentShiftSize (k:=k) (n:=n)
        let R := ginibreFrameSmoothLikelihoodShiftLog (k:=k) (n:=n) ε q W
        Integrable (fun x ↦ (c x)^4) μ → (∫ x, (c x)^4 ∂μ)≤A/W^4 →
        MemLp R 2 μ ∧ (∫ x, (R x)^2 ∂μ)≤C*((n+1:ℝ)/W)^2 := by
  obtain ⟨a,D,ha,hD,hShift⟩ := exists_ginibreFrameSmoothLikelihoodShiftLog_abs_le k
  obtain ⟨b,_,hb,_,hGrad⟩ := exists_ginibreFrameCoordinateClippedGradient (k:=k)
  obtain ⟨B,hB,hT⟩ := exists_integral_norm_ginibreFrameTangentCoordinates_pow_eight_le hδ hδ' (k+1)
  let C := 2*D^2*(1+A+Real.sqrt A*Real.sqrt B)
  refine ⟨min a b,C,lt_min ha hb,by unfold C; positivity,?_⟩
  intro q W ε hq hq' hW hε hCut n μ c R hcI hc
  let U := GinibreHermitianComponent (k+1) → RingIncrements (n+1)
  let z (x : U) := ‖ginibreFrameTangentCoordinates x‖
  let L := (n+1:ℝ)
  let h := L/W
  let P (x : U) := (c x)^2
  let Q (x : U) := (z x)^4
  let F (x : U) := 2*(D*W)^2*(L^2*(c x)^4+(P x)*(Q x))
  have hq₁ : q≤1 := hq'.trans (sub_le_self 1 hδ.le)
  have hd := hShift hq hq₁ hW hε (hCut.trans (min_le_left _ _)) (n:=n)
  have hGrad' := hGrad hq hq₁ hε (hCut.trans (min_le_right _ _))
  have hR : Measurable R := measurable_ginibreFrameSmoothLikelihoodShiftLog W hGrad'.1
  have hcM : Measurable c := measurable_ginibreFrameClosedTangentShiftSize
  have hz : Measurable z := continuous_norm.measurable.comp measurable_ginibreFrameTangentCoordinates
  have hT' := hT hq hq' hW n
  have hzI : Integrable (fun x ↦ (z x)^8) μ := hT'.1
  have hz₂ : (∫ x, (z x)^8 ∂μ)≤B*h^4 := hT'.2
  have hP : MemLp P 2 μ := (memLp_two_iff_integrable_sq (hcM.pow_const 2).aestronglyMeasurable).mpr
    (by simpa only [← pow_mul] using hcI)
  have hQ : MemLp Q 2 μ := (memLp_two_iff_integrable_sq (hz.pow_const 4).aestronglyMeasurable).mpr
    (by simpa only [← pow_mul] using hzI)
  have hPQ : Integrable (fun x ↦ P x*Q x) μ := hP.integrable_mul hQ
  have hPQ' : (∫ x, P x*Q x ∂μ)≤Real.sqrt (∫ x, (c x)^4 ∂μ)*Real.sqrt (∫ x, (z x)^8 ∂μ) := by
    have hp (x : U) : ‖P x‖=P x := Real.norm_of_nonneg (sq_nonneg _)
    have hq₀ (x : U) : ‖Q x‖=Q x := Real.norm_of_nonneg (by unfold Q; positivity)
    have hs := integral_mul_norm_le_sqrt_integral_sq hP hQ
    simp only [hp,hq₀,P,Q,← pow_mul] at hs
    exact hs
  have hPQBound : (∫ x, P x*Q x ∂μ)≤Real.sqrt A*Real.sqrt B*(h^2/W^2) := by
    refine hPQ'.trans ((mul_le_mul (Real.sqrt_le_sqrt hc) (Real.sqrt_le_sqrt hz₂)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
    rw [Real.sqrt_div hA,Real.sqrt_mul hB.le]
    have hOne : Real.sqrt (W^4)=W^2 := by
      rw [show (4:ℕ)=2*2 by rfl,pow_mul,Real.sqrt_sq (sq_nonneg W)]
    have hTwo : Real.sqrt (h^4)=h^2 := by
      rw [show (4:ℕ)=2*2 by rfl,pow_mul,Real.sqrt_sq (sq_nonneg h)]
    rw [hOne,hTwo]
    ring
  have hc₀ (x : U) : 0≤c x := ginibreFrameClosedTangentShiftSize_nonneg x
  have hF : Integrable F μ := ((hcI.const_mul (L^2)).add hPQ).const_mul (2*(D*W)^2)
  have hDom (x : U) : (R x)^2≤F x := by
    have hx := hd x
    change |R x|≤D*W*(L*(c x)^2+c x*(z x)^2) at hx
    have h := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs,mul_pow] at h
    refine h.trans ?_
    unfold F P Q
    have he :
        (L*(c x)^2+c x*(z x)^2)^2≤2*(L^2*(c x)^4+(c x)^2*(z x)^4) := by
      nlinarith only [sq_nonneg (L*(c x)^2-c x*(z x)^2)]
    exact (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq (by ring)
  have hRI : Integrable (fun x ↦ (R x)^2) μ := hF.mono' (hR.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hDom x)
  refine ⟨(memLp_two_iff_integrable_sq hR.aestronglyMeasurable).mpr hRI,
    (integral_mono hRI hF hDom).trans ?_⟩
  unfold F
  rw [integral_const_mul,integral_add (hcI.const_mul (L^2)) hPQ,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hc (sq_nonneg L)) hPQBound) (by positivity)).trans ?_
  have he : 2*(D*W)^2*(L^2*(A/W^4)+Real.sqrt A*Real.sqrt B*(h^2/W^2)) =
      2*D^2*(A+Real.sqrt A*Real.sqrt B)*h^2 := by
    unfold h
    field_simp
  rw [he]
  unfold C
  nlinarith only [show 0≤2*D^2*h^2 by positivity]

end NHBandPoisson
