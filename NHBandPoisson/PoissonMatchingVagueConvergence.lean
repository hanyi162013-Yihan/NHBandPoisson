module

public import NHBandPoisson.PlanarPoissonWindowState
public import NHBandPoisson.FinitePoissonStateMatching

/-! Spatial matching on expanding windows implies vague convergence
when the displacements tend to zero. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology CompactlySupported ENNReal BigOperators

namespace NHBandPoisson

open FinitePlanarPoisson PlanarVagueMeasure

theorem PlanarVagueMeasure.tendsto_iff_testIntegral {I : Type*} {l : Filter I}
    {p : I → PlanarVagueMeasure} {q : PlanarVagueMeasure} :
    Tendsto p l (𝓝 q) ↔ ∀ f : C_c(ℂ, ℝ), Tendsto (fun i ↦ testIntegral f (p i)) l (𝓝 (testIntegral f q)) := by
  refine ⟨fun h f ↦ (continuous_testIntegral f).continuousAt.tendsto.comp h,fun h ↦ ?_⟩
  apply isInducing_laplace.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro f
  apply tendsto_subtype_rng.mpr
  exact Real.continuous_exp.continuousAt.tendsto.comp (h f.val).neg

theorem PlanarVagueMeasure.testIntegral_eq_of_measure_restrict {p q : PlanarVagueMeasure}
    {U : Set ℂ} (hU : MeasurableSet U) (h : p.measure = q.measure.restrict U) (f : C_c(ℂ, ℝ))
    (hSupp : Function.support (f : ℂ → ℝ) ⊆ U) :
    testIntegral f p = testIntegral f q := by
  rw [testIntegral,testIntegral,h,← integral_indicator hU]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  by_cases hz : z ∈ U
  · exact indicator_of_mem hz _
  · rw [indicator_of_notMem hz]
    symm
    by_contra hne
    exact hz (hSupp hne)

theorem abs_testIntegral_sub_le_of_pointMatching {p q : State} {r : ℝ} (hMatch : MatchesWithin r p q)
    (f : C_c(ℂ, ℝ)) {K : Set ℂ} (hK : MeasurableSet K) {η : ℝ}
    (hNear : ∀ x y, ‖x-y‖ ≤ r → y ∈ K → |f x-f y| ≤ η)
    (hFar : ∀ x y, ‖x-y‖ ≤ r → y ∉ K → f x = f y) :
    |testIntegral f (configuration p) - testIntegral f (configuration q)| ≤
      η * (configuration q).measure.real K := by
  classical
  obtain ⟨e,he⟩ := hMatch
  let x (i : ↥(Finset.range q.1)) := p.2 (e.symm i).val
  let y (i : ↥(Finset.range q.1)) := q.2 i.val
  have hPair (i : ↥(Finset.range q.1)) : ‖x i-y i‖ ≤ r := by
    simpa only [x,y,Equiv.apply_symm_apply] using he (e.symm i)
  change |testIntegral f (ofFinite (fun i : ↥(Finset.range p.1) ↦ p.2 i.val))-
    testIntegral f (ofFinite y)| ≤ η*(ofFinite y).measure.real K
  rw [testIntegral_ofFinite,testIntegral_ofFinite,← Equiv.sum_comp e.symm (fun i ↦ f (p.2 i.val))]
  change |(∑ i,f (x i))-(∑ i,f (y i))| ≤ _
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |f (x i)-f (y i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, if y i∈K then η else 0 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : y i ∈ K
      · rw [ite_eq_left hi]
        exact hNear _ _ (hPair i) hi
      · rw [ite_eq_right hi,hFar _ _ (hPair i) hi,sub_self,abs_zero]
    _ = _ := by
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Measure.real,
        measure_ofFinite_eq_windowCount y hK,ENNReal.toReal_natCast,finitePointWindowCount,mul_comm]

set_option maxHeartbeats 1700000 in
theorem tendsto_vague_of_matchesWithin_expandingStateRestrictions
    (x : ℕ→PlanarVagueMeasure) (q : PlanarVagueMeasure) (u v : ℕ→State)
    (k : ℕ→ℕ) (hk : Tendsto k atTop atTop) {r : ℕ→ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hSource : ∀ n,(configuration (u n)).measure=(x n).measure.restrict (ball 0 (k n:ℝ)))
    (hRestrict : ∀ n,(configuration (v n)).measure=q.measure.restrict (ball 0 (k n:ℝ)))
    (hMatch : ∀ᶠ n in atTop,MatchesWithin (r n) (u n) (v n)) :
    Tendsto x atTop (𝓝 q) := by
  apply PlanarVagueMeasure.tendsto_iff_testIntegral.mpr
  intro f
  obtain ⟨R,hR,hSupp⟩ := f.hasCompactSupport.isBounded.subset_ball_lt 0 (0:ℂ)
  have hSupp' : Function.support (f : ℂ → ℝ) ⊆ ball (0:ℂ) R :=
    subset_closure.trans hSupp
  let K := closedBall (0:ℂ) (R+1)
  let C := q.measure.real K
  have hC : 0 ≤ C := measureReal_nonneg
  let U (n : ℕ) := ball (0:ℂ) (k n:ℝ)
  have hUK : ∀ᶠ n in atTop, K ⊆ U n := by
    obtain ⟨m,hm⟩ := exists_nat_gt (R+1)
    filter_upwards [hk.eventually_ge_atTop m] with n hn
    exact closedBall_subset_ball (hm.trans_le (by exact_mod_cast hn))
  have hSupK : Function.support (f : ℂ → ℝ) ⊆ K :=
    hSupp'.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε/(C+1)
  have hη : 0 < η := by unfold η; positivity
  have hηC : η*C < ε := by
    have hEq : η*(C+1)=ε := div_mul_cancel₀ _ (by positivity)
    nlinarith only [hEq,hη]
  let L := closedBall (0:ℂ) (R+2)
  have hUniform : UniformContinuousOn (f : ℂ → ℝ) L :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous f.continuous.continuousOn
  obtain ⟨d,hd,hUniform⟩ := Metric.uniformContinuousOn_iff.mp hUniform η hη
  have hClose : ∀ᶠ n in atTop, r n < min 1 d :=
    hr.eventually (gt_mem_nhds (lt_min zero_lt_one hd))
  filter_upwards [hUK,hClose,hMatch] with n hKU hn hnMatch
  let p := u n
  have hv : (configuration (v n)).measure = q.measure.restrict (U n) := hRestrict n
  have hV : (configuration (v n)).measure.real K = C := by
    rw [Measure.real,hv,Measure.restrict_apply measurableSet_closedBall,inter_eq_left.mpr hKU]
    rfl
  have hTestL : testIntegral f (configuration p) = testIntegral f (x n) :=
    testIntegral_eq_of_measure_restrict measurableSet_ball
      (hSource n) f (hSupK.trans hKU)
  have hTestR : testIntegral f (configuration (v n)) = testIntegral f q :=
    testIntegral_eq_of_measure_restrict measurableSet_ball hv f (hSupK.trans hKU)
  have hShift (a b : ℂ) (hab : ‖a-b‖ ≤ r n) : ‖a‖ ≤ 1+‖b‖ := calc
    ‖a‖ = ‖(a-b)+b‖ := by rw [sub_add_cancel]
    _ ≤ ‖a-b‖+‖b‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (hab.trans (hn.trans_le (min_le_left _ _)).le) le_rfl
  have hNear (a b : ℂ) (hab : ‖a-b‖ ≤ r n) (hb : b ∈ K) : |f a-f b| ≤ η := by
    have hbR : ‖b‖≤R+1 := by simpa only [K,mem_closedBall,dist_zero_right] using hb
    have hbL : b∈L := closedBall_subset_closedBall (by linarith) hb
    have haL : a∈L := by
      change dist a 0≤R+2
      rw [dist_zero_right]
      linarith only [hShift a b hab,hbR]
    have hDist : dist a b<d := by
      rw [dist_eq_norm]
      exact hab.trans_lt (hn.trans_le (min_le_right _ _))
    have he := hUniform a haL b hbL hDist
    simpa only [Real.dist_eq] using he.le
  have hFar (a b : ℂ) (hab : ‖a-b‖ ≤ r n) (hb : b ∉ K) : f a = f b := by
    have hb0 : f b=0 := by
      by_contra h
      exact hb (hSupK h)
    have ha0 : f a=0 := by
      by_contra h
      have ha : ‖a‖<R := by
        simpa only [mem_ball,dist_zero_right] using hSupp' h
      have hd' : ‖b-a‖≤r n := by rw [norm_sub_rev]; exact hab
      apply hb
      change dist b 0≤R+1
      rw [dist_zero_right]
      linarith only [hShift b a hd',ha]
    rw [ha0,hb0]
  have hErr := abs_testIntegral_sub_le_of_pointMatching (p:=p) (q:=v n) hnMatch f
    measurableSet_closedBall hNear hFar
  rw [hTestL,hTestR,hV] at hErr
  rw [Real.dist_eq]
  exact hErr.trans_lt hηC

set_option maxHeartbeats 1600000 in
theorem tendsto_configuration_of_matchesWithin_expandingRestrictions
    {J : ℕ → Type*} [∀ n, Fintype (J n)] (x : ∀ n, J n → ℂ) (q : PlanarVagueMeasure)
    (v : ℕ → State) (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hRestrict : ∀ n, (configuration (v n)).measure = q.measure.restrict (ball 0 (k n:ℝ)))
    (hMatch : ∀ᶠ n in atTop, MatchesWithin (r n) (windowState (ball 0 (k n:ℝ)) (x n)) (v n)) :
    Tendsto (fun n ↦ ofFinite (x n)) atTop (𝓝 q) :=
  tendsto_vague_of_matchesWithin_expandingStateRestrictions (fun n ↦ ofFinite (x n)) q
    (fun n ↦ windowState (ball 0 (k n:ℝ)) (x n)) v k hk hr
    (fun n ↦ measure_configuration_windowState_eq_restrict _ measurableSet_ball _) hRestrict hMatch

theorem tendsto_configuration_of_matchesWithin_expandingBalls
    {J : ℕ → Type*} [∀ n, Fintype (J n)] (x : ∀ n, J n → ℂ) (q : PlanarPoissonSample.State)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hMatch : ∀ᶠ n in atTop,
      let U := ball (0:ℂ) (k n:ℝ)
      MatchesWithin (r n) (windowState U (x n)) (PlanarPoissonSample.boundedWindowState (k n) U q)) :
    Tendsto (fun n ↦ ofFinite (x n)) atTop (𝓝 (PlanarPoissonSample.configuration q)) :=
  tendsto_configuration_of_matchesWithin_expandingRestrictions x (PlanarPoissonSample.configuration q)
    (fun n ↦ PlanarPoissonSample.boundedWindowState (k n) (ball 0 (k n:ℝ)) q) k hk hr
    (fun n ↦ by
      rw [PlanarPoissonSample.configuration_boundedWindowState (k n) measurableSet_ball Subset.rfl]
      rfl) hMatch

theorem tendsto_configuration_of_matchesWithin_expandingBall
    {J : ℕ → Type*} [∀ n, Fintype (J n)] (x : ∀ n, J n → ℂ) (q : PlanarPoissonSample.State)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hMatch : ∀ᶠ n in atTop,
      let U := ball (0:ℂ) ((n+1:ℕ):ℝ)
      MatchesWithin (r n) (windowState U (x n)) (PlanarPoissonSample.boundedWindowState (n+1) U q)) :
    Tendsto (fun n ↦ ofFinite (x n)) atTop (𝓝 (PlanarPoissonSample.configuration q)) :=
  tendsto_configuration_of_matchesWithin_expandingBalls x q (fun n ↦ n+1)
    (tendsto_atTop_mono (fun n ↦ Nat.le_succ n) tendsto_id) hr hMatch

end NHBandPoisson
