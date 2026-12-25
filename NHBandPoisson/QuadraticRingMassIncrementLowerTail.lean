module

public import NHBandPoisson.QuadraticRingGridIncrementLowerTail
public import NHBandPoisson.QuadraticRingMassIncrementMoments
public import NHBandPoisson.CriticalRingMassQuadraticVariationLower

/-! On a bounded log-profile event, the normalized exponential
preserves a reference increment lower tail uniformly over all grid lags. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

theorem ringScaledBlockMassPath_ge_exp_neg_norm {L : ℕ} (hL : 0 < L)
    {a : ℝ} (ha : 0 ≤ a) (f : C(unitInterval, ℝ)) (t : unitInterval) :
    Real.exp (-(2*a*‖f‖)) ≤ ringScaledBlockMassPath L a f t := by
  let b := a*‖f‖
  let E := exponentialPath a f
  let m := ringPathSiteMean L E
  have hm : 0 < m := ringPathSiteMean_exponentialPath_pos hL a f
  have hAbs (u : unitInterval) : |a*f u| ≤ b := by
    rw [abs_mul,abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm u) ha
  have hE (u : unitInterval) : Real.exp (-b) ≤ E u ∧ E u ≤ Real.exp b := by
    change Real.exp (-b) ≤ Real.exp (a*f u) ∧ Real.exp (a*f u) ≤ Real.exp b
    exact ⟨Real.exp_le_exp.mpr (neg_le_of_abs_le (hAbs u)),
      Real.exp_le_exp.mpr ((le_abs_self _).trans (hAbs u))⟩
  have hM : m ≤ Real.exp b := by
    unfold m
    rw [ringPathSiteMean_apply]
    apply (div_le_iff₀ (Nat.cast_pos.mpr hL)).mpr
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin L))) fun j _ ↦ (hE (quadraticRingSiteTime j)).2)
  have hInv : Real.exp (-b) ≤ m⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hm hM
  change Real.exp (-(2*a*‖f‖)) ≤ m⁻¹*E t
  calc
    _ = Real.exp (-b)*Real.exp (-b) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [b]
      ring
    _ ≤ _ := mul_le_mul hInv (hE t).1 (Real.exp_nonneg _) (inv_nonneg.mpr hm.le)

theorem exists_uniform_quadraticRing_scaledMassIncrement_lowerTail
    {A₀ A : ℝ} (hA₀ : 0 < A₀) :
    ∃ b > (0:ℝ), ∃ d > (0:ℝ), ∀ {q W : ℝ}, 0 ≤ q → q ≤ 1-(1/2:ℝ) → 0 < W →
      ∀ k : ℕ, A₀ ≤ ((k+1:ℕ):ℝ)/W → ((k+1:ℕ):ℝ)/W ≤ A →
      ∀ j : Fin (k+1), 0 < j.val → blockCoordinate j ≤ 1/2 →
        let S := ringScaledBlockMassReadout (k+1) W
        let Q := (quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements (k+1)))
        d ≤ Q.real {y | b*Real.sqrt (blockCoordinate j) < |S y (quadraticRingSiteTime j)-S y 0|} := by
  let p := (gaussianReal 0 1).real (Ioo (1:ℝ) 2)
  have hp : 0 < p := stdGaussian_Ioo_one_two_real_pos
  have hDecay : Tendsto (fun T : ℝ ↦ 12*Real.exp (-(1/576:ℝ)*T^2)) atTop (𝓝 0) := by
    have hPow : Tendsto (fun T : ℝ ↦ (1/576:ℝ)*T^2) atTop atTop :=
      (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).const_mul_atTop (by norm_num)
    simpa only [Function.comp_apply,neg_mul,mul_zero] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hPow)).const_mul (12:ℝ)
  obtain ⟨T,hTail,hSmall⟩ :=
    ((eventually_measureReal_quadraticRingInterpolatedPath_norm_gt_le_exp
      (by norm_num : (0:ℝ) < 1/2) (by norm_num)).and
      (hDecay.eventually (Iio_mem_nhds (by positivity : 0 < p/2)))).exists
  let e := Real.exp (-(2*Real.sqrt A*T))
  let b := e*Real.sqrt A₀/2
  have he : 0 < e := Real.exp_pos _
  refine ⟨b,by dsimp [b]; positivity, p/2,by positivity,?_⟩
  intro q W hq hBulk hW k hLower hUpper j hj hHalf S Q
  let L := k+1
  let c := Real.sqrt ((L:ℝ)/W)
  let T₀ := ringIncrementPathReadout L (Real.sqrt (W/(L:ℝ)))
  let P := (quadraticRingInterpolatedPathLaw q W L : Measure C(unitInterval, ℝ))
  let H := ringScaledBlockMassPath L c
  let u := quadraticRingSiteTime j
  let V : Set C(unitInterval, ℝ) := {f | b*Real.sqrt (blockCoordinate j) < |H f u-H f 0|}
  let G : Set C(unitInterval, ℝ) := {f | Real.sqrt (blockCoordinate j)/2 < |f u-f 0|}
  let M : Set C(unitInterval, ℝ) := {f | T < ‖f‖}
  have hP : Q.map T₀ = P := congrArg ProbabilityMeasure.toMeasure
    (quadraticRingGaussianIncrementLaw_map_path q W k)
  have hV : MeasurableSet V := measurableSet_lt measurable_const
    (((continuous_eval_const u).comp (continuous_ringScaledBlockMassPath (Nat.succ_pos k) c)).sub
      ((continuous_eval_const (0:unitInterval)).comp (continuous_ringScaledBlockMassPath (Nat.succ_pos k) c))).abs.measurable
  have h₀ : p ≤ P.real G :=
    stdGaussian_Ioo_one_two_real_le_quadraticRing_gridIncrement_tail hq hBulk hW j hj hHalf
  have hT' : P.real M ≤ p/2 := by
    refine (hTail hq hBulk hW (Nat.succ_pos k)).trans ?_
    norm_num at hSmall ⊢
    exact hSmall.le
  have hS : G ⊆ V ∪ M := by
    intro f hf
    by_cases hBad : f ∈ M
    · exact Or.inr hBad
    have hNorm : ‖f‖ ≤ T := le_of_not_gt hBad
    have hc₀ : 0 < c := (Real.sqrt_pos.mpr hA₀).trans_le (Real.sqrt_le_sqrt hLower)
    have hMin (t : unitInterval) : e ≤ H f t := by
      refine (Real.exp_le_exp.mpr ?_).trans
        (ringScaledBlockMassPath_ge_exp_neg_norm (Nat.succ_pos k) hc₀.le f t)
      apply neg_le_neg
      have hProd : c*‖f‖ ≤ Real.sqrt A*T :=
        mul_le_mul (Real.sqrt_le_sqrt hUpper) hNorm (norm_nonneg _) (Real.sqrt_nonneg A)
      linarith only [hProd]
    have h := mul_abs_log_sub_log_le he (hMin u) (hMin 0)
    change e*|Real.log (ringScaledBlockMassPath L c f u)-Real.log (ringScaledBlockMassPath L c f 0)| ≤
      |H f u-H f 0| at h
    rw [log_ringScaledBlockMassPath_sub (Nat.succ_pos k),abs_mul,abs_of_pos hc₀,← mul_assoc] at h
    have hh := mul_lt_mul_of_pos_left (show Real.sqrt (blockCoordinate j)/2 < |f u-f 0| from hf)
      (mul_pos he hc₀)
    apply Or.inl
    change b*Real.sqrt (blockCoordinate j) < |H f u-H f 0|
    refine lt_of_le_of_lt ?_ (hh.trans_le h)
    unfold b
    have hb := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hLower) he.le)
      (div_nonneg (Real.sqrt_nonneg (blockCoordinate j)) (by norm_num : (0:ℝ) ≤ 2))
    linarith only [hb]
  have hB : p ≤ P.real V+P.real M :=
    h₀.trans ((measureReal_mono hS).trans (measureReal_union_le V M))
  have hLowerTail : p/2 ≤ P.real V := by linarith only [hB,hT']
  rw [← hP,map_measureReal_apply (continuous_ringIncrementPathReadout _ _).measurable hV] at hLowerTail
  exact hLowerTail

end NHBandPoisson
