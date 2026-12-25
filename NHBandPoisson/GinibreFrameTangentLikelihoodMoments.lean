module

public import NHBandPoisson.GinibreFrameTangentLikelihood
public import NHBandPoisson.GinibreQuarticStepError

/-! The additive clipped likelihood has order-L/W first and second errors
and a bounded fourth moment. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

set_option maxHeartbeats 4000000 in
theorem exists_ginibreFrameTangentLikelihood_smallScale_moments
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) :
    ∃ ε₀ C : ℝ, 0<ε₀ ∧ 0<C ∧
      ∀ {n : ℕ}, 3≤n+1 → ∀ {q W ε : ℝ}, 0≤q → q≤1-δ → 0<W → 0<ε → ε≤ε₀ →
        (n+1:ℝ)/W≤1 →
      let μ := ginibrePositiveFrameTangentGaussian (k+1) n q W
      let Z (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) :=
        Real.exp (-W*ginibreFrameTangentClippedRemainder ε q x)
      let h := (n+1:ℝ)/W
      Integrable Z μ ∧ |(∫ x, Z x ∂μ)-1|≤C*h ∧
        Integrable (fun x ↦ (Z x-1)^2) μ ∧ (∫ x, (Z x-1)^2 ∂μ)≤C*h ∧
        Integrable (fun x ↦ (Z x)^4) μ ∧ (∫ x, (Z x)^4 ∂μ)≤C := by
  obtain ⟨a,A,ha,hA,hTilt⟩ := exists_integral_exp_ginibreFrameTangentClippedRemainder_bounds hδ hδ' k 4
  obtain ⟨b,B,hb,hB,hSq⟩ := exists_ginibreFrameTangentLikelihood_sq_error_le hδ hδ' k
  let C := A+A*Real.exp A+B*(2*Real.exp (2*B)+2)+Real.exp (4*A)
  refine ⟨min a b,C,lt_min ha hb,by unfold C; positivity,?_⟩
  intro n hn q W ε hq hq' hW hε hCut hh μ Z h
  have h₀ : 0≤h := by unfold h; positivity
  have h₁ := hTilt hn hq hq' hW hε (hCut.trans (min_le_left _ _)) (s:=-1) (by norm_num)
  have h₄ := hTilt hn hq hq' hW hε (hCut.trans (min_le_left _ _)) (s:=-4) (by norm_num)
  have hFour (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) :
      (Z x)^4=Real.exp ((-4:ℝ)*W*ginibreFrameTangentClippedRemainder ε q x) := by
    unfold Z
    rw [← Real.exp_nat_mul]
    push_cast
    congr 1
    ring
  have he : A*(n+1)/W=A*h := by unfold h; ring
  have he₄ : A*(4:ℝ)*(n+1)/W=4*A*h := by unfold h; ring
  have hI : Integrable Z μ := by simpa only [Z,neg_mul,one_mul] using h₁.1
  have hL : Real.exp (-(A*h))≤∫ x, Z x ∂μ := by
    simpa only [Z,neg_mul,one_mul,abs_neg,abs_one,mul_one,he] using h₁.2.1
  have hU : (∫ x, Z x ∂μ)≤Real.exp (A*h) := by
    simpa only [Z,neg_mul,one_mul,abs_neg,abs_one,mul_one,he] using h₁.2.2
  have hCap₄ : (∫ x, (Z x)^4 ∂μ)≤Real.exp (4*A*h) := by
    simp_rw [hFour]
    simpa only [abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤4),he₄] using h₄.2.2
  have hM : |(∫ x, Z x ∂μ)-1|≤C*h := by
    apply abs_le.mpr
    constructor
    · have hE := Real.add_one_le_exp (-(A*h))
      have hAC : A≤C := by
        unfold C
        linarith only [show 0≤A*Real.exp A by positivity,
          show 0≤B*(2*Real.exp (2*B)+2) by positivity,Real.exp_nonneg (4*A)]
      have hBound := mul_le_mul_of_nonneg_right hAC h₀
      linarith only [hE,hL,hBound]
    · have hExp := ginibre_exp_sub_one_le_mul_exp (A*h)
      have hH : Real.exp (A*h)≤Real.exp A :=
        Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hh hA.le).trans_eq (mul_one _))
      have hA' : A*Real.exp A≤C := by
        unfold C
        nlinarith only [hA.le,show 0≤B*(2*Real.exp (2*B)+2) by positivity,Real.exp_nonneg (4*A)]
      have hU' := mul_le_mul_of_nonneg_left hH (mul_nonneg hA.le h₀)
      have hUp := mul_le_mul_of_nonneg_right hA' h₀
      linarith only [hU,hExp,hU',hUp]
  obtain ⟨hSI,hSB⟩ := hSq hn hq hq' hW hε (hCut.trans (min_le_right _ _))
  have hbEq : B*(n+1)/W=B*h := by unfold h; ring
  rw [hbEq] at hSB
  have hS : (∫ x, (Z x-1)^2 ∂μ)≤C*h := by
    have hExp := ginibre_exp_sub_one_le_mul_exp (2*(B*h))
    have hNeg := Real.add_one_le_exp (-(B*h))
    have hH : Real.exp (2*(B*h))≤Real.exp (2*B) :=
      Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hh hB.le])
    have hUp := mul_le_mul_of_nonneg_left hH (by positivity : 0≤2*(B*h))
    have hBQ : B*(2*Real.exp (2*B)+2)≤C := by
      unfold C
      nlinarith only [hA.le,show 0≤A*Real.exp A by positivity,Real.exp_nonneg (4*A)]
    have hB' := mul_le_mul_of_nonneg_right hBQ h₀
    exact hSB.trans (by linarith only [hExp,hNeg,hUp,hB'])
  refine ⟨hI,hM,hSI,hS,by simp_rw [hFour]; exact h₄.1,?_⟩
  have hExp₄ : Real.exp (4*A*h)≤Real.exp (4*A) :=
    Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (mul_one _))
  refine hCap₄.trans (hExp₄.trans ?_)
  unfold C
  linarith only [hA.le,show 0≤A*Real.exp A by positivity,show 0≤B*(2*Real.exp (2*B)+2) by positivity]

end NHBandPoisson
