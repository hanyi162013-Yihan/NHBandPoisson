module

public import NHBandPoisson.GinibreFrameConstantShiftMoments
public import NHBandPoisson.GinibreFrameJacobianTangentMoments

/-! The exact quadratic partition in tangent units differs from one only
by the diagonal Jacobian and the nonnegative closure displacement cost. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

variable {k n : ℕ}
local notation "U" => (GinibreHermitianComponent (k+1) → RingIncrements (n+1))

def ginibreFrameQuadraticClosureCost (q W : ℝ) (x : U) : ℝ :=
  (W*((1-q)/3)*(n+1:ℝ))*ginibreFrameClosedTangentShiftSize x^2

def ginibreFrameQuadraticLikelihood (q W : ℝ) (x : U) : ℝ :=
  ginibreFrameDiagonalJacobian (ginibreFrameTangentFreeCoordinates x) *
    Real.exp (-ginibreFrameQuadraticClosureCost q W x)

theorem ginibreFrameQuadraticClosureCost_eq (q W : ℝ) (x : U) :
    ginibreFrameQuadraticClosureCost q W x=
      W*(ginibrePositiveFrameQuadratic q (ginibreFrameClosedTangentField x)-
        ginibrePositiveFrameQuadratic q (ginibrePositiveFrameTangentField x)) := by
  rw [ginibreFrameClosedTangentField_quadratic_shift,ginibreFrameQuadraticClosureCost]
  ring

theorem measurable_ginibreFrameQuadraticClosureCost (q W : ℝ) :
    Measurable (ginibreFrameQuadraticClosureCost (k:=k) (n:=n) q W) :=
  (measurable_ginibreFrameClosedTangentShiftSize.pow_const 2).const_mul _

theorem ginibreFrameQuadraticClosureCost_nonneg {q W : ℝ} (hW : 0≤W) (hq : q≤1)
    (x : U) : 0≤ginibreFrameQuadraticClosureCost q W x := by
  unfold ginibreFrameQuadraticClosureCost
  positivity

theorem measurable_ginibreFrameQuadraticLikelihood (q W : ℝ) :
    Measurable (ginibreFrameQuadraticLikelihood (k:=k) (n:=n) q W) :=
  (measurable_ginibreFrameDiagonalJacobian.comp measurable_ginibreFrameTangentFreeCoordinates).mul
    (Real.continuous_exp.measurable.comp (measurable_ginibreFrameQuadraticClosureCost q W).neg)

theorem exists_integral_ginibreFrameQuadraticLikelihood_mean_error_le
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) :
    ∃ C > (0:ℝ), ∀ {n : ℕ} {q W : ℝ}, 0≤q → q≤1-δ → 0<W → (n+1:ℝ)/W≤1 →
      let μ := ginibrePositiveFrameTangentGaussian (k+1) n q W
      let Y := ginibreFrameQuadraticLikelihood (k:=k) (n:=n) q W
      Integrable Y μ ∧ |(∫ x, Y x ∂μ)-1|≤C*((n+1:ℝ)/W) := by
  obtain ⟨A,hA,hFourth⟩ := exists_ginibreFrameClosedTangentShiftSize_fourth_le hδ hδ' k
  obtain ⟨B,hB,hJac⟩ := exists_ginibreFrameDiagonalJacobianTangent_moments hδ hδ' k
  obtain ⟨K,hK,hJac₂⟩ := exists_integral_pow_ginibreFrameJacobianTangent_le hδ hδ' k 2
  refine ⟨B+Real.sqrt K*Real.sqrt A,by positivity,?_⟩
  intro n q W hq hq' hW hh μ Y
  let Samples := GinibreHermitianComponent (k+1) → RingIncrements (n+1)
  let J (x : Samples) := ginibreFrameDiagonalJacobian (ginibreFrameTangentFreeCoordinates x)
  let D := ginibreFrameQuadraticClosureCost (k:=k) (n:=n) q W
  let h := (n+1:ℝ)/W
  let p : GinibreFrameBulkParameters δ := ⟨n,q,W,hq,hq',hW,hh⟩
  let c := ginibreFrameClosedTangentShiftSize (k:=k) (n:=n)
  let s := W*((1-q)/3)*(n+1:ℝ)
  have hq₁ : q≤1 := hq'.trans (sub_le_self _ hδ.le)
  have hD₀ (x : Samples) : 0≤D x := ginibreFrameQuadraticClosureCost_nonneg hW.le hq₁ x
  have hJ₀ (x : Samples) : 0≤J x := (ginibreFrameDiagonalJacobian_pos _).le
  have hD : Measurable D := measurable_ginibreFrameQuadraticClosureCost q W
  have hJ : Measurable J := measurable_ginibreFrameDiagonalJacobian.comp
    measurable_ginibreFrameTangentFreeCoordinates
  have hY : Measurable Y := measurable_ginibreFrameQuadraticLikelihood q W
  have he (x : Samples) : (D x)^2=s^2*(c x)^4 := by
    unfold D ginibreFrameQuadraticClosureCost s c
    ring
  have hDI : Integrable (fun x ↦ (D x)^2) μ := by
    simp_rw [he]
    exact (hFourth p).1.const_mul _
  have hDE : (∫ x, (D x)^2 ∂μ)≤A*h^2 := by
    simp_rw [he]
    rw [integral_const_mul]
    have hE := mul_le_mul_of_nonneg_left (hFourth p).2 (sq_nonneg s)
    change _ ≤ s^2*(A/W^4) at hE
    refine hE.trans ?_
    have hS : 0≤s := by unfold s; positivity
    have hs : s≤W*(n+1:ℝ) := by
      unfold s
      have hb : (1-q)/3≤(1:ℝ) := by linarith
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hW.le)
        (by positivity)).trans_eq (by ring)
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hS hs _) (by positivity)).trans_eq ?_
    unfold h
    field_simp
  obtain ⟨hJi,hJMean,_,_⟩ := hJac hq hq' hW hh
  obtain ⟨hJ₂,hJK⟩ := hJac₂ hq hq' hW hh
  have hY₀ (x : Samples) : 0≤Y x := mul_nonneg (hJ₀ x) (Real.exp_nonneg _)
  have hBound (x : Samples) : Y x≤J x := by
    change J x*Real.exp (-D x)≤J x
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hD₀ x)))
      (hJ₀ x)).trans_eq (mul_one _)
  have hYI : Integrable Y μ := hJi.mono' hY.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hY₀ x)]; exact hBound x)
  have hJp : MemLp J 2 μ := (memLp_two_iff_integrable_sq hJ.aestronglyMeasurable).mpr hJ₂
  have hDp : MemLp D 2 μ := (memLp_two_iff_integrable_sq hD.aestronglyMeasurable).mpr hDI
  have hDiff (x : Samples) : J x-Y x≤J x*D x := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-D x)) (hJ₀ x)
    change J x-J x*Real.exp (-D x)≤J x*D x
    linarith only [h]
  have hHolder := integral_mul_norm_le_sqrt_integral_sq hJp hDp
  simp_rw [fun x ↦ Real.norm_of_nonneg (hJ₀ x),fun x ↦ Real.norm_of_nonneg (hD₀ x)] at hHolder
  have hEr : (∫ x, J x-Y x ∂μ)≤Real.sqrt K*Real.sqrt A*h := by
    refine (integral_mono (hJi.sub hYI) (hJp.integrable_mul hDp) hDiff).trans
      (hHolder.trans ((mul_le_mul (Real.sqrt_le_sqrt hJK) (Real.sqrt_le_sqrt hDE)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_))
    rw [Real.sqrt_mul hA.le,Real.sqrt_sq (div_nonneg (by positivity) hW.le),mul_assoc]
  refine ⟨hYI,?_⟩
  have hEr₀ : 0≤∫ x, J x-Y x ∂μ := integral_nonneg fun x ↦ sub_nonneg.mpr (hBound x)
  rw [integral_sub hJi hYI] at hEr hEr₀
  obtain ⟨hL,hU⟩ := abs_le.mp hJMean
  apply abs_le.mpr
  constructor <;> nlinarith only [hEr,hEr₀,hL,hU,mul_nonneg
    (mul_nonneg (Real.sqrt_nonneg K) (Real.sqrt_nonneg A)) (div_nonneg (by positivity : 0≤(n+1:ℝ)) hW.le)]

end NHBandPoisson
