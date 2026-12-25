module

public import NHBandPoisson.GinibrePhysicalSchurGradeZero
public import NHBandPoisson.GinibrePhysicalFrameEnvelopeMoments

/-! A global retained-frame majorant for the source integral at
grade zero. Its quartic coefficient is fixed before taking moments. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "B[" k "]" => FlagLowerEntry (k+1)

set_option maxHeartbeats 2600000 in
theorem exists_ginibreRingPhysicalGradeZeroIntegral_envelope (k : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ {l : ℕ} (x : X[k,l]) (a : ℂ) (z : F[k] → ℂ) {W : ℝ},
      0<W → ‖a‖≤1 →
      (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤1/160) →
      ginibreRingPhysicalGradeZeroIntegral a x z W≤
        ENNReal.ofReal (Real.exp (C*W*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)))*
          (ENNReal.ofReal (2*(ginibrePhysicalSchurHeight x)^2))^(Fintype.card B[k]) := by
  obtain ⟨c,hc,Hmix⟩ := exists_abs_ginibreRingPhysicalSchurMixedError_le k
  refine ⟨c^2/2,by positivity,?_⟩
  intro l x a z W hW ha hx
  let T (t : B[k] → ℂ) := schurFlagUpperOfSpectral (fun i ↦ z i-a) t
  let N := (l+1:ℝ)*W
  let Q := ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)
  let u := c*Real.sqrt (W*Q)
  have hQ : 0≤Q := ginibreFrameFieldQuartic_nonneg _
  have hN : 0<N := by unfold N; positivity
  have hNu : N/(l+1:ℝ)=W := by unfold N; field_simp
  have hLin (t : B[k] → ℂ) :
      Real.exp (-(W*ginibreRingPhysicalSchurCost x (T t)+W*ginibreRingPhysicalSchurMixedError a x (T t)))≤
        Real.exp (c^2/2*W*Q)*Real.exp (-(W*ginibreRingPhysicalSchurCost x (T t))/2) := by
    let E := W*ginibreRingPhysicalSchurCost x (T t)
    let m := W*ginibreRingPhysicalSchurMixedError a x (T t)
    have hE : 0≤E := mul_nonneg hW.le (ginibreRingPhysicalSchurCost_nonneg _ _)
    have hm : |m|≤u*Real.sqrt E := by
      rw [show m=W*ginibreRingPhysicalSchurMixedError a x (T t) from rfl,abs_mul,abs_of_pos hW]
      refine (mul_le_mul_of_nonneg_left (Hmix x a (T t) ha hx) hW.le).trans_eq ?_
      unfold u E
      rw [Real.sqrt_mul hW.le,Real.sqrt_mul hW.le]
      nth_rw 1 [← Real.sq_sqrt hW.le]
      ring
    have hu : u^2=c^2*W*Q := by unfold u; rw [mul_pow,Real.sq_sqrt (mul_nonneg hW.le hQ)]; ring
    have hYoung : u*Real.sqrt E≤(E+u^2)/2 := by
      nlinarith only [sq_nonneg (Real.sqrt E-u),Real.sq_sqrt hE]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change -(E+m)≤c^2/2*W*Q+(-E)/2
    linarith only [neg_abs_le m,hm,hYoung,hu,show c^2/2*W*Q=(c^2*W*Q)/2 by ring]
  have hI : (∫⁻ t : B[k] → ℂ, ENNReal.ofReal
      (Real.exp (-(W*ginibreRingPhysicalSchurCost x (T t)+W*ginibreRingPhysicalSchurMixedError a x (T t)))))≤
      ENNReal.ofReal (Real.exp (c^2/2*W*Q))*
        ∫⁻ t : B[k] → ℂ, ENNReal.ofReal (Real.exp (-(W*ginibreRingPhysicalSchurCost x (T t))/2)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro t
    dsimp only
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hLin t)
  have hG := lintegral_ginibreRingPhysicalSchurGaussian_le x (fun i ↦ z i-a) hN
    (ginibrePhysicalSchurHeight_pos x) (norm_ginibreFramePhysicalPrefix_le_polynomial x)
  rw [hNu] at hG
  simp only [neg_mul] at hG ⊢
  change (ENNReal.ofReal (N/Real.pi))^(Fintype.card B[k])*_≤_
  refine (mul_le_mul' le_rfl hI).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul' le_rfl (hG.trans_eq ?_)
  rw [ENNReal.ofReal_pow (by positivity)]

end NHBandPoisson
