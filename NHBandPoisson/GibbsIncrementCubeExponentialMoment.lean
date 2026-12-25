module

public import NHBandPoisson.PinnedRingGibbsScoreMoment
public import NHBandPoisson.FlatScoreInverseCoordinate
public import NHBandPoisson.AbsoluteExponentialMoments

/-! A single increment has a uniform exponential moment on the
small-increment cube after multiplication by the square root of width. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

set_option maxHeartbeats 6000000 in
theorem exists_lintegral_exp_abs_increment_restrictCube_le :
    ∃ C > (0:ℝ), ∀ {q δ W L r : ℝ} (_hq : 0 ≤ q) (_hδ : 0 < δ) (_hδ' : δ ≤ 1)
      (_hBulk : q ≤ 1-δ) (_hW : 1 ≤ W) (_hL : 0 ≤ L) (_hgap : L < W/2)
      (_hr : 0 ≤ r) (_hr' : r ≤ 1) (_hScale : Real.sqrt W*r^2 ≤ 1)
      (k : ℕ) {H : RingIncrements (k+1) → ℝ} (_hH : Measurable H)
      (_hLip : ∀ y z, H y-H z ≤ L*∑ i, |y.val i-z.val i|)
      (hFin : (∫⁻ y, gibbsWeight q W H y ∂pinnedIncrementMeasure k) ≠ ∞)
      (j : Fin (k+1)),
      (∫⁻ y in incrementCube (k+1) r, ENNReal.ofReal (Real.exp (Real.sqrt W*|y.val j|))
        ∂(pinnedRingGibbsProbabilityLaw k q W H hFin : Measure (RingIncrements (k+1)))) ≤
        ENNReal.ofReal (2*Real.exp ((9/δ)*(C+L)+7*(9/δ)^2)) := by
  obtain ⟨C,hC,hLocal⟩ := exists_periodicScore_quadratic_error
  refine ⟨C,hC,?_⟩
  intro q δ W L r hq hδ hδ' hBulk hW hL hgap hr hr' hScale k H hH hLip hFin j
  let A := 9/δ
  let t := Real.sqrt W
  let P : Measure (RingIncrements (k+1)) := pinnedRingGibbsProbabilityLaw k q W H hFin
  let U := incrementCube (k+1) r
  obtain ⟨v,hTest,hNorm,hSquare⟩ := exists_flatScoreDirection_for_coordinate hq hδ hδ' hBulk j
  have hWp : 0 < W := zero_lt_one.trans_le hW
  have ht : 0 < t := Real.sqrt_pos.mpr hWp
  have ht₁ : 1 ≤ t := Real.sqrt_one ▸ Real.sqrt_le_sqrt hW
  have ht₂ : t^2 = W := Real.sq_sqrt hWp.le
  have hA : 0 ≤ A := by unfold A; positivity
  have hMeas := measurable_scoreAlong q v
  have hShift (y : RingIncrements (k+1)) (hy : y ∈ U) :
      t*|y.val j| ≤ t*|scoreAlong q v y|+A*C := by
    have hErr (i : Fin (k+1)) :
        |periodicScore q y.val i-flatScoreLinear q (k+1) y.val i| ≤ C*r^2 :=
      hLocal q r hq (by linarith) hr hr' y.val hy i
    have hEq : scoreAlong q v y-y.val j =
        ∑ i, v.val i*(periodicScore q y.val i-flatScoreLinear q (k+1) y.val i) := by
      rw [← hTest y,scoreAlong]
      simp only [mul_sub,Finset.sum_sub_distrib]
    have hBound : |scoreAlong q v y-y.val j| ≤ A*(C*r^2) := by
      rw [hEq]
      calc
        _ ≤ ∑ i, |v.val i*(periodicScore q y.val i-flatScoreLinear q (k+1) y.val i)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, |v.val i| * (C*r^2) := by
          simp_rw [abs_mul]
          exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hErr i) (abs_nonneg _)
        _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right hNorm (by positivity)
    have hY : |y.val j| ≤ |scoreAlong q v y|+A*(C*r^2) := by
      have h := abs_add_le (scoreAlong q v y) (y.val j-scoreAlong q v y)
      rw [show scoreAlong q v y+(y.val j-scoreAlong q v y) = y.val j by ring,abs_sub_comm] at h
      exact h.trans (add_le_add le_rfl hBound)
    have h := mul_le_mul_of_nonneg_left hY ht.le
    have hR := mul_le_mul_of_nonneg_left hScale (mul_nonneg hA hC.le)
    linarith only [h,hR]
  let M := ENNReal.ofReal (Real.exp (L*A+7*A^2))
  have hSigned (s : ℝ) (hs : |s| = t) :
      (∫⁻ y, ENNReal.ofReal (Real.exp (s*scoreAlong q v y)) ∂P) ≤ M := by
    have hs' : s^2 = W := by rw [← sq_abs,hs,ht₂]
    have hRate : t/W ≤ 1 := by
      apply (div_le_one hWp).mpr
      rw [← ht₂]
      nlinarith [sq_nonneg (t-1)]
    have h := lintegral_exp_scoreAlong_pinnedRingGibbsProbabilityLaw_le
      hq hδ hδ' hBulk hWp hgap k hH hLip hFin v s
    refine h.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    rw [hs,hs',div_self hWp.ne',mul_one]
    exact add_le_add (mul_le_mul (mul_le_of_le_one_right hL hRate) hNorm
      (Finset.sum_nonneg fun i _ ↦ abs_nonneg (v.val i)) hL)
      (mul_le_mul_of_nonneg_left hSquare (by norm_num))
  have hAbs : (∫⁻ y, ENNReal.ofReal (Real.exp (t*|scoreAlong q v y|)) ∂P) ≤ M+M :=
    (lintegral_exp_abs_le_signed_sum P hMeas t).trans
      (add_le_add (hSigned t (abs_of_nonneg ht.le)) (hSigned (-t) (by rw [abs_neg,abs_of_nonneg ht.le])))
  let K := ENNReal.ofReal (Real.exp (A*C))
  let F (y : RingIncrements (k+1)) := ENNReal.ofReal (Real.exp (t*|scoreAlong q v y|))
  have hAbsMeas : Measurable (fun y ↦ |scoreAlong q v y|) := continuous_abs.measurable.comp hMeas
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (hAbsMeas.const_mul t).exp
  change (∫⁻ y in U, ENNReal.ofReal (Real.exp (t*|y.val j|)) ∂P) ≤ _
  calc
    _ ≤ ∫⁻ y in U, K*F y ∂P := by
      refine setLIntegral_mono (measurable_const.mul hF) fun y hy ↦ ?_
      unfold K F
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,
        add_comm (A*C) (t*|scoreAlong q v y|)]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hShift y hy))
    _ ≤ ∫⁻ y, K*F y ∂P := by
      simpa only [Measure.restrict_univ] using lintegral_mono_set (f:=fun y ↦ K*F y) (subset_univ U)
    _ ≤ K*(M+M) := by rw [lintegral_const_mul _ hF]; gcongr
    _ = _ := by
      change K*(M+M) = ENNReal.ofReal (2*Real.exp (A*(C+L)+7*A^2))
      unfold K M
      rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _),
        ← ENNReal.ofReal_mul (Real.exp_nonneg _),← two_mul,← mul_assoc,mul_comm (Real.exp (A*C)) 2,
        mul_assoc,← Real.exp_add]
      rw [show A*C+(L*A+7*A^2) = A*(C+L)+7*A^2 by ring]

end NHBandPoisson
