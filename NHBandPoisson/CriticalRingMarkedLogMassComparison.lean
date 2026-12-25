module

public import NHBandPoisson.RingEigenlineLogSquaredClipping
public import NHBandPoisson.EventuallyBoundedSelections
public import NHBandPoisson.PoissonSwitchBridgeEnergySmallDeficitKolmogorov

/-! The marked log-mass path law is comparable to one origin
quadratic reference, uniformly over shrinking spectral windows. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

def markedRingLogMassPathReadout {W : ℕ} (k : ℕ) (P : BandMatrix W (k+1)) : C(unitInterval, ℝ) :=
  ringIncrementPathReadout (k+1) (Real.sqrt ((W:ℝ)/((k+1:ℕ):ℝ)))
    (pinnedIncrementEquiv k (markedLogMassProfile P))

theorem measurable_markedRingLogMassPathReadout (W k : ℕ) :
    Measurable (markedRingLogMassPathReadout (W := W) k) :=
  (continuous_ringIncrementPathReadout _ _).measurable.comp
    ((pinnedIncrementEquiv k).continuous.measurable.comp measurable_markedLogMassProfile)

theorem rightPointwiseEigenlineKernel_map_markedRingLogMassPathReadout
    (m k : ℕ) (hk : 4 ≤ k+1) (z : ℂ) :
    let T := ringIncrementPathReadout (k+1) (Real.sqrt (((m+2:ℕ):ℝ)/((k+1:ℕ):ℝ)))
    (rightPointwiseEigenlineKernel (m+1) k z).map (markedRingLogMassPathReadout k) =
      (((rightEigenlineIncrementLaw m k hk z).map T) : Measure C(unitInterval, ℝ)) := by
  intro T
  rw [ProbabilityMeasure.toMeasure_map]
  let I := pinnedIncrementEquiv k ∘ markedLogMassProfile (W := m+2) (k := k)
  change (rightPointwiseEigenlineKernel (m+1) k z).map (T ∘ I) =
    ((rightPointwiseEigenlineKernel (m+1) k z).map I).map T
  exact (Measure.map_map (continuous_ringIncrementPathReadout _ _).measurable
    ((pinnedIncrementEquiv k).continuous.measurable.comp measurable_markedLogMassProfile)).symm

private theorem sqrt_add_le_sum_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a+b) ≤ Real.sqrt a+Real.sqrt b := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (add_nonneg ha hb)]
  nlinarith only [Real.sq_sqrt ha,Real.sq_sqrt hb,
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

private theorem event_comparison_of_clipping_and_tv {a p q q₀ K e v : ℝ}
    (ha : 0 ≤ a) (hK : 1 ≤ K) (he : 0 ≤ e) (hv : 0 ≤ v)
    (hq₀ : 0 ≤ q₀)
    (heA : e ≤ a) (hTv : |q-q₀| ≤ v)
    (hP : p ≤ e+K*(Real.sqrt e+Real.sqrt q))
    (hQ : q ≤ K*(Real.sqrt (e+K*Real.sqrt e)+Real.sqrt p)) :
    let d := a+Real.sqrt a+Real.sqrt (a+Real.sqrt a)+v+Real.sqrt v
    p ≤ K^2*(d+Real.sqrt q₀) ∧ q₀ ≤ K^2*(d+Real.sqrt p) := by
  intro d
  have hk : 0 ≤ K := zero_le_one.trans hK
  have hK₂ : K ≤ K^2 := by rw [pow_two]; exact le_mul_of_one_le_left hk hK
  have hK₁₂ : 1 ≤ K^2 := hK.trans hK₂
  obtain ⟨hTV₁,hTV₂⟩ := abs_le.mp hTv
  have hQa : q ≤ q₀+v := by linarith only [hTV₂]
  have hQb : q₀ ≤ q+v := by linarith only [hTV₁]
  have hR₁ := (Real.sqrt_le_sqrt hQa).trans (sqrt_add_le_sum_sqrt hq₀ hv)
  have hR₂ : Real.sqrt (e+K*Real.sqrt e) ≤ K*Real.sqrt (a+Real.sqrt a) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
    have hh := add_le_add (heA.trans (le_mul_of_one_le_left ha hK₁₂))
      (mul_le_mul hK₂ (Real.sqrt_le_sqrt heA) (Real.sqrt_nonneg _) (by positivity))
    exact hh.trans_eq (by ring)
  constructor
  · refine hP.trans ?_
    calc
      _ ≤ a+K*(Real.sqrt a+(Real.sqrt q₀+Real.sqrt v)) :=
        add_le_add heA (mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt heA) hR₁) hk)
      _ ≤ K^2*a+K^2*(Real.sqrt a+(Real.sqrt q₀+Real.sqrt v)) :=
        add_le_add (le_mul_of_one_le_left ha hK₁₂) (mul_le_mul_of_nonneg_right hK₂ (by positivity))
      _ ≤ K^2*(d+Real.sqrt q₀) := by
        dsimp [d]
        nlinarith only [mul_nonneg (sq_nonneg K) hv,
          mul_nonneg (sq_nonneg K) (Real.sqrt_nonneg (a+Real.sqrt a))]
  · refine hQb.trans ((add_le_add hQ (le_refl _)).trans ?_)
    calc
      _ ≤ K*(K*Real.sqrt (a+Real.sqrt a)+Real.sqrt p)+v :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add hR₂ le_rfl) hk) le_rfl
      _ = K^2*Real.sqrt (a+Real.sqrt a)+K*Real.sqrt p+v := by ring
      _ ≤ K^2*Real.sqrt (a+Real.sqrt a)+K^2*Real.sqrt p+K^2*v :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hK₂ (Real.sqrt_nonneg _)))
          (le_mul_of_one_le_left hv hK₁₂)
      _ ≤ K^2*(d+Real.sqrt p) := by
        dsimp [d]
        nlinarith only [mul_nonneg (sq_nonneg K) ha,
          mul_nonneg (sq_nonneg K) (Real.sqrt_nonneg a),
          mul_nonneg (sq_nonneg K) (Real.sqrt_nonneg v)]

set_option maxHeartbeats 7500000 in
theorem exists_eventually_uniform_rightKernel_logMassPath_comp
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A : ℝ} (hA : 0 < A)
    (hRatio : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0)) :
    ∃ C > (0:ℝ), ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧ (∀ n, 0 ≤ d n) ∧
      ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ r n → ∀ U : Set C(unitInterval, ℝ), MeasurableSet U →
        let P := (rightPointwiseEigenlineKernel (m n+1) (k n) z).map
          (markedRingLogMassPathReadout (k n))
        let Q := (quadraticRingInterpolatedPathLaw 0 ((m n+2:ℕ):ℝ) (k n+1) : Measure C(unitInterval, ℝ))
        P.real U ≤ C*(d n+Real.sqrt (Q.real U)) ∧ Q.real U ≤ C*(d n+Real.sqrt (P.real U)) := by
  let W (n : ℕ) : ℝ := (m n+2:ℕ)
  let E (n : ℕ) : ℝ := ((k n+1:ℕ):ℝ)*(r n)^2
  let a (n : ℕ) := 2*A*(W n)⁻¹
  let v (n : ℕ) := Real.exp (3*E n)-1
  let d (n : ℕ) := a n+Real.sqrt (a n)+Real.sqrt (a n+Real.sqrt (a n))+v n+Real.sqrt (v n)+(W n)⁻¹
  have hW (n : ℕ) : 0 < W n := by dsimp [W]; positivity
  have hE (n : ℕ) : 0 ≤ E n := by dsimp [E]; positivity
  have ha (n : ℕ) : 0 ≤ a n := by dsimp [a]; positivity [hW n]
  have hv (n : ℕ) : 0 ≤ v n :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) (hE n)))
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity [ha n,hv n,hW n]
  have hInv := tendsto_inv_atTop_zero.comp hWidth
  have hAl : Tendsto a atTop (𝓝 0) := by
    simpa only [a,Function.comp_def,mul_zero] using hInv.const_mul (2*A)
  have hVl : Tendsto v atTop (𝓝 0) := by
    have hh := hRadius.const_mul (3:ℝ)
    rw [mul_zero] at hh
    simpa only [v,Function.comp_def,Real.exp_zero,sub_self] using
      (((Real.continuous_exp.tendsto 0).comp hh).sub_const 1)
  have hSqrt {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
      Tendsto (fun n ↦ Real.sqrt (f n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hf
  have hdLim : Tendsto d atTop (𝓝 0) := by
    have h := hAl.add (hSqrt hAl)
    rw [add_zero] at h
    simpa only [d,Function.comp_def,add_zero] using
      (((h.add (hSqrt h)).add hVl).add (hSqrt hVl)).add hInv
  let X := C(unitInterval, ℝ)
  let S (n : ℕ) : Set (ℂ × Set X) := {u | ‖u.1‖ ≤ r n ∧ MeasurableSet u.2}
  let P (n : ℕ) (z : ℂ) := (rightPointwiseEigenlineKernel (m n+1) (k n) z).map
    (markedRingLogMassPathReadout (k n))
  let Q (n : ℕ) := (quadraticRingInterpolatedPathLaw 0 (W n) (k n+1) : Measure X)
  let F (n : ℕ) (u : ℂ × Set X) :=
    max ((P n u.1).real u.2/(d n+Real.sqrt ((Q n).real u.2)))
      ((Q n).real u.2/(d n+Real.sqrt ((P n u.1).real u.2)))
  have hS (n : ℕ) : (S n).Nonempty := ⟨(0,∅),by simp [S,hr n]⟩
  have hAll (f : ℕ → ℂ × Set X) (hf : ∀ n, f n ∈ S n) :
      ∃ C : ℝ, ∀ᶠ n in atTop, F n (f n) ≤ C := by
    let z (n : ℕ) := (f n).1
    let q (n : ℕ) := ‖z n‖^2
    have hz (n : ℕ) : ‖z n‖ ≤ 1 := ((hf n).1 : ‖z n‖ ≤ r n).trans (hr' n)
    have hEnergy (n : ℕ) : ((k n+1:ℕ):ℝ)*q n ≤ E n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hf n).1 2) (by positivity)
    have hq (n : ℕ) : 0 ≤ q n := sq_nonneg _
    have hqLim : Tendsto q atTop (𝓝 0) :=
      squeeze_zero hq (fun n ↦ (le_mul_of_one_le_left (hq n) (by exact_mod_cast Nat.succ_pos (k n))).trans
        (hEnergy n)) hRadius
    have hBulk : ∀ᶠ n in atTop, q n ≤ 1/6 :=
      (hqLim.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/6))).mono fun _ hn ↦ hn.le
    have hBulk' : ∀ᶠ n in atTop, q n ≤ 1-1/2 := hBulk.mono fun _ hn ↦ hn.trans (by norm_num)
    have hB : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*q n ≤ 1 :=
      (hRadius.eventually (Iio_mem_nhds zero_lt_one)).mono fun n hn ↦ (hEnergy n).trans hn.le
    obtain ⟨K,hK,hCmp⟩ := exists_eventually_rightEigenlineIncrementLaw_comp_quad_of_logSquaredClipping
      m k z hk hz hWidth hBulk' hA.le zero_le_one (D := 2) (by norm_num) hRatio hB
    let J := max 1 K
    have hJ : 1 ≤ J := le_max_left _ _
    refine ⟨J^2,?_⟩
    filter_upwards [hCmp,hRatio,hBulk,hWidth.eventually_ge_atTop (Real.exp 1)] with n hn hRn hBn hWn
    let B := (f n).2
    let T := ringIncrementPathReadout (k n+1) (Real.sqrt (W n/((k n+1:ℕ):ℝ)))
    let U := T ⁻¹' B
    let μ := (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements (k n+1)))
    let ν := (quadraticRingGaussianIncrementLaw (q n) (W n) (k n) : Measure (RingIncrements (k n+1)))
    let ν₀ := (quadraticRingGaussianIncrementLaw 0 (W n) (k n) : Measure (RingIncrements (k n+1)))
    let e := 2*((k n+1:ℕ):ℝ)*Real.exp (-(2*Real.log (W n)))
    have hT : Measurable T := (continuous_ringIncrementPathReadout _ _).measurable
    have hBM : MeasurableSet B := (hf n).2
    have hUM := hT hBM
    have hLog : 1 ≤ Real.log (W n) := Real.log_exp 1 ▸ Real.log_le_log (Real.exp_pos _) hWn
    have hLog₀ : 0 < Real.log (W n) := zero_lt_one.trans_le hLog
    have hU : 2*Real.log (W n) ≤ 2*(Real.log (W n))^2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hLog₀.le hLog) (by norm_num)
    have he : 0 ≤ e := by dsimp [e]; positivity
    have heA : e ≤ a n := by
      have heq : Real.exp (-(2*Real.log (W n))) = ((W n)^2)⁻¹ := by
        rw [Real.exp_neg,show (2:ℝ) = ((2:ℕ):ℝ) from rfl,Real.exp_nat_mul,Real.exp_log (hW n)]
      unfold e a
      rw [heq]
      calc
        _ = 2*(((k n+1:ℕ):ℝ)/W n)*(W n)⁻¹ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRn (by norm_num)) (by positivity [hW n])
    obtain ⟨hP,hQ⟩ := hn (2*Real.log (W n)) (mul_pos (by norm_num) hLog₀) hU U hUM
    have hP' : μ.real U ≤ e+J*(Real.sqrt e+Real.sqrt (ν.real U)) :=
      hP.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    have hQ' : ν.real U ≤ J*(Real.sqrt (e+J*Real.sqrt e)+Real.sqrt (μ.real U)) := by
      refine hQ.trans (mul_le_mul (le_max_right _ _) ?_ (by positivity) (zero_le_one.trans hJ))
      exact add_le_add (Real.sqrt_le_sqrt (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))) le_rfl
    have hTv : |ν.real U-ν₀.real U| ≤ v n := by
      refine (abs_probReal_sub_le_half_tvDist ν ν₀ hUM).trans ?_
      have h := tvDist_quadraticRingGaussianIncrementLaw_zero_le (hq n) hBn (hW n) (k n)
      refine (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)).trans ?_
      rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      apply sub_le_sub_right (Real.exp_le_exp.mpr _) 1
      have hk' : (k n:ℝ) ≤ ((k n+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ (k n)
      have hh := (mul_le_mul_of_nonneg_right hk' (hq n)).trans (hEnergy n)
      exact (by nlinarith only [hh] : 3*q n*(k n:ℝ) ≤ 3*E n)
    have h := event_comparison_of_clipping_and_tv (ha n) hJ he (hv n)
      measureReal_nonneg heA hTv hP' hQ'
    have hD : a n+Real.sqrt (a n)+Real.sqrt (a n+Real.sqrt (a n))+v n+Real.sqrt (v n) ≤ d n :=
      le_add_of_nonneg_right (inv_nonneg.mpr (hW n).le)
    have hPe : (P n (z n)).real B = μ.real U := by
      unfold P
      rw [rightPointwiseEigenlineKernel_map_markedRingLogMassPathReadout (m n) (k n) (hk n),
        ProbabilityMeasure.toMeasure_map,map_measureReal_apply hT hBM]
    have hQe : (Q n).real B = ν₀.real U := by
      unfold Q
      rw [← quadraticRingGaussianIncrementLaw_map_path 0 (W n) (k n),
        ProbabilityMeasure.toMeasure_map,map_measureReal_apply hT hBM]
    change max ((P n (z n)).real B/(d n+Real.sqrt ((Q n).real B)))
      ((Q n).real B/(d n+Real.sqrt ((P n (z n)).real B))) ≤ _
    rw [hPe,hQe]
    apply max_le
    · exact (div_le_iff₀ (by positivity [hd n])).mpr
        (h.1.trans (mul_le_mul_of_nonneg_left (add_le_add hD le_rfl) (sq_nonneg _)))
    · exact (div_le_iff₀ (by positivity [hd n])).mpr
        (h.2.trans (mul_le_mul_of_nonneg_left (add_le_add hD le_rfl) (sq_nonneg _)))
  obtain ⟨C,hC⟩ := exists_eventually_forall_mem_le_of_along_selections S hS F hAll
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),d,hdLim,(fun n ↦ (hd n).le),?_⟩
  filter_upwards [hC] with n hn z hz U hU
  have h := (hn (z,U) ⟨hz,hU⟩).trans (le_max_left C 1)
  exact ⟨(div_le_iff₀ (by positivity [hd n])).mp ((le_max_left _ _).trans h),
    (div_le_iff₀ (by positivity [hd n])).mp ((le_max_right _ _).trans h)⟩

end NHBandPoisson
