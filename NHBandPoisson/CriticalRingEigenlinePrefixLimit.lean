module

public import NHBandPoisson.CriticalRingEigenlineCoordinateLimit
public import NHBandPoisson.RingNormalizedArcDirection
public import NHBandPoisson.PinnedRingGibbsLinearFunctionalLimit
public import NHBandPoisson.PinnedRingGibbsWeightedLinearFunctionalLimit

/-! Log masses across a growing arc have Gaussian differences at the
diffusive scale, with variance tending to 3/2. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace NHBandPoisson

theorem tendsto_sqrt_arcLength_mul_log_div_sqrt_width {L : ℕ → ℕ} {W : ℕ → ℝ}
    (hWidth : Tendsto W atTop atTop)
    (hRate : Tendsto (fun n ↦ (L n:ℝ)*(Real.log (W n))^2/W n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ Real.log (W n)*Real.sqrt (L n:ℝ)/Real.sqrt (W n)) atTop (𝓝 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).comp hRate
  rw [Real.sqrt_zero] at h
  refine h.congr' ?_
  filter_upwards [(Real.tendsto_log_atTop.comp hWidth).eventually_ge_atTop (0:ℝ)] with n hn
  change 0 ≤ Real.log (W n) at hn
  change Real.sqrt ((L n:ℝ)*(Real.log (W n))^2/W n) =
    Real.log (W n)*Real.sqrt (L n:ℝ)/Real.sqrt (W n)
  rw [Real.sqrt_div (by positivity),Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq_eq_abs,
    abs_of_nonneg hn,mul_comm (Real.sqrt (L n:ℝ))]

theorem tendsto_arcLength_div_width_of_logSquared {L : ℕ → ℕ} {W : ℕ → ℝ}
    (hW : ∀ n, 0 < W n) (hWidth : Tendsto W atTop atTop)
    (hRate : Tendsto (fun n ↦ (L n:ℝ)*(Real.log (W n))^2/W n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (L n:ℝ)/W n) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (Nat.cast_nonneg _) (hW n).le) ?_ hRate
  filter_upwards [(Real.tendsto_log_atTop.comp hWidth).eventually_ge_atTop (1:ℝ)] with n hn
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _)
    (one_le_pow₀ hn)) (hW n).le

theorem tendsto_sqrt_arcLength_div_sqrt_width {L : ℕ → ℕ} {W : ℕ → ℝ}
    (hRate : Tendsto (fun n ↦ (L n:ℝ)/W n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ Real.sqrt (L n:ℝ)/Real.sqrt (W n)) atTop (𝓝 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).comp hRate
  rw [Real.sqrt_zero] at h
  exact h.congr fun n ↦ Real.sqrt_div (Nat.cast_nonneg _) _

set_option maxHeartbeats 16000000 in
theorem exists_tendsto_tvDist_rightEigenlineArcProduct_near_origin_of_sublinear
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hBulk : ∀ n, ‖z n‖^2 ≤ 1-(1/2:ℝ))
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 ≤ A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (hEnergy : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*‖z n‖^2) atTop (𝓝 0))
    (s j : ∀ n, Fin (k n+1)) (hj : ∀ n, 0 < (j n).val) (hArc : Tendsto (fun n ↦ (j n).val) atTop atTop)
    (hRate : Tendsto (fun n ↦ ((j n).val:ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0))
    (D : ∀ n, RingIncrements (k n+1) →L[ℝ] ℝ)
    (hD : ∀ n, D n = ringNormalizedArcEval (s n) (j n)) :
    ∃ (v : ∀ n, RingIncrements (k n+1)) (hV : ∀ n, 0 < D n (v n)),
      (∀ n (y : RingIncrements (k n+1)),
        (∑ i, (v n).val i*flatScoreLinear (‖z n‖^2) (k n+1) y.val i) =
          D n y) ∧
      (∀ n, (∑ i, |(v n).val i|) ≤ 18*Real.sqrt ((j n).val:ℝ)) ∧
      Tendsto (fun n ↦ D n (v n)) atTop (𝓝 (3/2:ℝ)) ∧
      Tendsto (fun n ↦
        let P := (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements (k n+1)))
        let T := linearFunctionalSplit (D n) (v n) (hV n).ne'
          (Real.sqrt ((m n+2:ℕ):ℝ)) (Real.sqrt_pos.mpr (by positivity)).ne'
        let μ := P.map T
        tvDist μ ((gaussianReal 0 (3/2:ℝ).toNNReal).prod (μ.map Prod.snd))) atTop (𝓝 0) := by
  let W (n : ℕ) : ℝ := (m n+2:ℕ)
  let L (n : ℕ) := k n+1
  let q (n : ℕ) := ‖z n‖^2
  let F := D
  let d (n : ℕ) : ℝ := (j n).val
  have hW (n : ℕ) : 0 < W n := by dsimp [W]; positivity
  have hq (n : ℕ) : 0 ≤ q n := sq_nonneg _
  have hq' (n : ℕ) : q n ≤ 1/2 := by have h := hBulk n; linarith only [h]
  have hqLim : Tendsto q atTop (𝓝 0) := by
    refine squeeze_zero hq (fun n ↦ ?_) hEnergy
    exact le_mul_of_one_le_left (hq n) (by exact_mod_cast Nat.succ_pos (k n))
  have hz (n : ℕ) : ‖z n‖ ≤ 1 := by nlinarith only [hBulk n,sq_nonneg (‖z n‖-1)]
  let M (n : ℕ) := 44+24*Real.sqrt (3*W n)*‖z n‖
  let M₀ := 44+24*Real.sqrt (3/A₀)
  have hM (n : ℕ) : 0 ≤ M n := by dsimp [M]; positivity
  have hM₀ : 0 ≤ M₀ := by dsimp [M₀]; positivity
  have hBound : ∀ᶠ n in atTop, M n ≤ M₀ := by
    filter_upwards [hLower,hEnergy.eventually (Iio_mem_nhds zero_lt_one)] with n hn hE
    have hWL : A₀*W n ≤ ((k n+1:ℕ):ℝ) := (le_div_iff₀ (hW n)).mp hn
    have hProd := (mul_le_mul_of_nonneg_right hWL (hq n)).trans hE.le
    have hWq : W n*q n ≤ 1/A₀ := (le_div_iff₀ hA₀).mpr (by linarith only [hProd])
    have hV : (Real.sqrt (3*W n)*‖z n‖)^2 ≤ 3/A₀ := by
      rw [mul_pow,Real.sq_sqrt (by positivity [hW n])]
      change 3*W n*q n ≤ _
      have h := mul_le_mul_of_nonneg_left hWq (by norm_num : (0:ℝ) ≤ 3)
      convert h using 1 <;> ring
    have hSQ := Real.le_sqrt_of_sq_le hV
    unfold M M₀
    linarith only [hSQ]
  let H (n : ℕ) (y : RingIncrements (L n)) :=
    Real.log (ringJacobianPrefactor (m n) (k n) (z n) y).toReal
  have hH (n : ℕ) : Measurable (H n) :=
    Real.measurable_log.comp (ENNReal.measurable_toReal.comp (measurable_ringJacobianPrefactor _ _ _))
  have hLip (n : ℕ) := log_ringJacobianPrefactor_sub_le_of_sqrtEnergy (m n) (k n)
    (by have := hk n; omega) (z n) (hz n)
  have hGibbs (n : ℕ) := ringProfileWeight_eq_gibbsWeight_jacobian (m n) (k n)
    (by have := hk n; omega) (z n) (hz n)
  have hFin (n : ℕ) : (∫⁻ y, gibbsWeight (q n) (W n) (H n) y ∂pinnedIncrementMeasure (k n)) ≠ ∞ := by
    have he : (∫⁻ y, gibbsWeight (q n) (W n) (H n) y ∂pinnedIncrementMeasure (k n)) =
        ∫⁻ y, ringProfileWeight (m n) (k n) (z n) y ∂pinnedIncrementMeasure (k n) :=
      lintegral_congr fun y ↦ (hGibbs n y).symm
    rw [he]
    exact ringProfileWeight_lintegral_ne_top (m n) (k n) (hk n) (z n)
  have hLaw (n : ℕ) : rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) =
      pinnedRingGibbsProbabilityLaw (k n) (q n) (W n) (H n) (hFin n) := by
    rw [rightEigenlineIncrementLaw_eq_profile _ _ (hk n) _ (hz n),
      pointwisePinnedIncrementProbabilityLaw_eq_gibbs_of_weight_at_energy _ _ (hk n) _ (hz n) (q n)
        (hH n) (hGibbs n) (hFin n)]
  choose v hRep hV hNorm hSup hApprox using fun n ↦ exists_normalizedArcDirection (s n) (j n) (hj n) (hq n) (hq' n)
  simp_rw [← hD] at hRep hV hApprox
  have hdPos (n : ℕ) : 0 < d n := Nat.cast_pos.mpr (hj n)
  have hd : Tendsto d atTop atTop := tendsto_natCast_atTop_atTop.comp hArc
  have hFrac : Tendsto (fun n ↦ d n/(L n:ℝ)) atTop (𝓝 0) := by
    have h := hRate.div_const A₀
    rw [zero_div] at h
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (hdPos n).le (Nat.cast_nonneg _)) ?_ h
    filter_upwards [hLower] with n hn
    have hWL := (le_div_iff₀ (hW n)).mp hn
    rw [div_div]
    exact div_le_div_of_nonneg_left (hdPos n).le (mul_pos (hW n) hA₀) (by rwa [mul_comm])
  let U (n : ℕ) := (1-d n/(L n:ℝ))/(2*(1-q n)/3)
  have hU : Tendsto U atTop (𝓝 (3/2:ℝ)) := by
    have h₁ := hFrac.const_sub 1
    have h₂ := ((hqLim.const_sub 1).const_mul 2).div_const 3
    norm_num at h₁ h₂
    have h := h₁.div h₂ (by norm_num : (2/3:ℝ) ≠ 0)
    norm_num at h
    exact h
  have hVarErr : Tendsto (fun n ↦ |F n (v n)-U n|) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hd).const_mul (6:ℝ)
    rw [mul_zero] at h
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) h
    change |F n (v n)-U n| ≤ 6*(d n)⁻¹
    rw [← div_eq_mul_inv]
    exact hApprox n
  have hErr : Tendsto (fun n ↦ F n (v n)-U n) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    simpa only [Real.dist_eq,sub_zero,abs_abs] using Metric.tendsto_nhds.mp hVarErr ε hε
  have hVar : Tendsto (fun n ↦ F n (v n)) atTop (𝓝 (3/2:ℝ)) := by
    have h := hErr.add hU
    rw [zero_add] at h
    exact h.congr fun n ↦ sub_add_cancel _ _
  have hLow : ∀ᶠ n in atTop, (1:ℝ)/2 ≤ F n (v n) :=
    (hVar.eventually (Ioi_mem_nhds (by norm_num : (1:ℝ)/2 < 3/2))).mono fun _ h ↦ h.le
  let K (n : ℕ) := 36*Real.sqrt (d n)
  have hK₀ (n : ℕ) : 0 ≤ K n := by dsimp [K]; positivity
  have hN : ∀ᶠ n in atTop, (∑ i, |(v n).val i|) ≤ K n*F n (v n) := by
    filter_upwards [hLow] with n hn
    have h := mul_le_mul_of_nonneg_left hn (hK₀ n)
    exact (hNorm n).trans (by dsimp [K,d] at h; linarith only [h])
  have hS : ∀ᶠ n in atTop, ∀ i, |(v n).val i| ≤ 18*F n (v n) := by
    filter_upwards [hLow,hd.eventually_ge_atTop (1:ℝ)] with n hn hn'
    have hSqrt : 1 ≤ Real.sqrt (d n) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hn'
    intro i
    refine (hSup n i).trans ((div_le_self (by norm_num) hSqrt).trans ?_)
    linarith only [hn]
  have hRate' : Tendsto (fun n ↦ K n/Real.sqrt (W n)) atTop (𝓝 0) := by
    have h := (tendsto_sqrt_arcLength_div_sqrt_width hRate).const_mul (36:ℝ)
    rw [mul_zero] at h
    exact h.congr fun n ↦ by dsimp [K,W,d]; ring
  have hTV := tendsto_tvDist_pinnedRingGibbsLinearFunctionalProduct_of_sumNorm
    q W M k (fun n ↦ by have := hk n; omega) hq hBulk hW hWidth hM hA hBound hUpper
    H hH hLip hFin F v hV hRep (by norm_num : 0 < (3/2:ℝ)) hVar (by norm_num : (0:ℝ) ≤ 18) hS
    K hK₀ hN hRate'
  let P (n : ℕ) := (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements (L n)))
  let T (n : ℕ) := linearFunctionalSplit (F n) (v n) (hV n).ne' (Real.sqrt (W n)) (Real.sqrt_pos.mpr (hW n)).ne'
  let μ (n : ℕ) := (P n).map (T n)
  let γ (n : ℕ) := gaussianReal 0 (F n (v n)).toNNReal
  let G := gaussianReal 0 (3/2:ℝ).toNNReal
  have hP : Tendsto (fun n ↦ tvDist (μ n) ((γ n).prod ((μ n).map Prod.snd))) atTop (𝓝 0) := by
    refine hTV.congr fun n ↦ ?_
    simp only [μ,P,T,γ,hLaw n]
  have hG := tendsto_tvDist_gaussianReal_zero_of_variance_tendsto hV (by norm_num : 0 < (3/2:ℝ)) hVar
  have hSmall := hP.add hG
  rw [add_zero] at hSmall
  refine ⟨v,hV,hRep,hNorm,hVar,squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ ?_) hSmall⟩
  have hProb : IsProbabilityMeasure (μ n) :=
    (Measure.isProbabilityMeasure_map_iff (T n).continuous.measurable.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure ((μ n).map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr hProb
  have hCompare := tvDist_triangle (μ n) ((γ n).prod ((μ n).map Prod.snd)) (G.prod ((μ n).map Prod.snd))
  rw [tvDist_prod_right_eq_of_probability] at hCompare
  exact hCompare

theorem exists_tendsto_tvDist_rightEigenlineArcProduct_near_origin
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hBulk : ∀ n, ‖z n‖^2 ≤ 1-(1/2:ℝ))
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 ≤ A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (hEnergy : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*‖z n‖^2) atTop (𝓝 0))
    (s j : ∀ n, Fin (k n+1)) (hj : ∀ n, 0 < (j n).val) (hArc : Tendsto (fun n ↦ (j n).val) atTop atTop)
    (hRate : Tendsto (fun n ↦ ((j n).val:ℝ)*(Real.log ((m n+2:ℕ):ℝ))^2/((m n+2:ℕ):ℝ)) atTop (𝓝 0))
    (D : ∀ n, RingIncrements (k n+1) →L[ℝ] ℝ)
    (hD : ∀ n, D n = ringNormalizedArcEval (s n) (j n)) :
    ∃ (v : ∀ n, RingIncrements (k n+1)) (hV : ∀ n, 0 < D n (v n)),
      (∀ n (y : RingIncrements (k n+1)),
        (∑ i, (v n).val i*flatScoreLinear (‖z n‖^2) (k n+1) y.val i) =
          D n y) ∧
      (∀ n, (∑ i, |(v n).val i|) ≤ 18*Real.sqrt ((j n).val:ℝ)) ∧
      Tendsto (fun n ↦ D n (v n)) atTop (𝓝 (3/2:ℝ)) ∧
      Tendsto (fun n ↦
        let P := (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements (k n+1)))
        let T := linearFunctionalSplit (D n) (v n) (hV n).ne'
          (Real.sqrt ((m n+2:ℕ):ℝ)) (Real.sqrt_pos.mpr (by positivity)).ne'
        let μ := P.map T
        tvDist μ ((gaussianReal 0 (3/2:ℝ).toNNReal).prod (μ.map Prod.snd))) atTop (𝓝 0) := by
  exact exists_tendsto_tvDist_rightEigenlineArcProduct_near_origin_of_sublinear
    m k z hk hWidth hBulk hA₀ hA hLower hUpper hEnergy s j hj hArc
    (tendsto_arcLength_div_width_of_logSquared (fun n ↦ by positivity) hWidth hRate) D hD

set_option maxHeartbeats 16000000 in
theorem exists_tendsto_tvDist_rightEigenlinePrefixProduct_near_origin_of_sublinear
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hBulk : ∀ n, ‖z n‖^2 ≤ 1-(1/2:ℝ))
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 ≤ A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (hEnergy : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*‖z n‖^2) atTop (𝓝 0))
    (j : ∀ n, Fin (k n+1)) (hj : ∀ n, 0 < (j n).val) (hArc : Tendsto (fun n ↦ (j n).val) atTop atTop)
    (hRate : Tendsto (fun n ↦ ((j n).val:ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0)) :
    ∃ (v : ∀ n, RingIncrements (k n+1)) (hV : ∀ n, 0 < ringNormalizedPrefixEval (j n) (v n)),
      (∀ n (y : RingIncrements (k n+1)),
        (∑ i, (v n).val i*flatScoreLinear (‖z n‖^2) (k n+1) y.val i) =
          ringNormalizedPrefixEval (j n) y) ∧
      (∀ n, (∑ i, |(v n).val i|) ≤ 18*Real.sqrt ((j n).val:ℝ)) ∧
      Tendsto (fun n ↦ ringNormalizedPrefixEval (j n) (v n)) atTop (𝓝 (3/2:ℝ)) ∧
      Tendsto (fun n ↦
        let P := (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements (k n+1)))
        let T := linearFunctionalSplit (ringNormalizedPrefixEval (j n)) (v n) (hV n).ne'
          (Real.sqrt ((m n+2:ℕ):ℝ)) (Real.sqrt_pos.mpr (by positivity)).ne'
        let μ := P.map T
        tvDist μ ((gaussianReal 0 (3/2:ℝ).toNNReal).prod (μ.map Prod.snd))) atTop (𝓝 0) := by
  exact exists_tendsto_tvDist_rightEigenlineArcProduct_near_origin_of_sublinear
    m k z hk hWidth hBulk hA₀ hA hLower hUpper hEnergy (fun _ ↦ 0) j hj hArc hRate
    (fun n ↦ ringNormalizedPrefixEval (j n)) (fun n ↦ (ringNormalizedArcEval_zero_start (j n)).symm)

theorem exists_tendsto_tvDist_rightEigenlinePrefixProduct_near_origin
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hBulk : ∀ n, ‖z n‖^2 ≤ 1-(1/2:ℝ))
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 ≤ A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (hEnergy : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*‖z n‖^2) atTop (𝓝 0))
    (j : ∀ n, Fin (k n+1)) (hj : ∀ n, 0 < (j n).val) (hArc : Tendsto (fun n ↦ (j n).val) atTop atTop)
    (hRate : Tendsto (fun n ↦ ((j n).val:ℝ)*(Real.log ((m n+2:ℕ):ℝ))^2/((m n+2:ℕ):ℝ)) atTop (𝓝 0)) :
    ∃ (v : ∀ n, RingIncrements (k n+1)) (hV : ∀ n, 0 < ringNormalizedPrefixEval (j n) (v n)),
      (∀ n (y : RingIncrements (k n+1)),
        (∑ i, (v n).val i*flatScoreLinear (‖z n‖^2) (k n+1) y.val i) =
          ringNormalizedPrefixEval (j n) y) ∧
      (∀ n, (∑ i, |(v n).val i|) ≤ 18*Real.sqrt ((j n).val:ℝ)) ∧
      Tendsto (fun n ↦ ringNormalizedPrefixEval (j n) (v n)) atTop (𝓝 (3/2:ℝ)) ∧
      Tendsto (fun n ↦
        let P := (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements (k n+1)))
        let T := linearFunctionalSplit (ringNormalizedPrefixEval (j n)) (v n) (hV n).ne'
          (Real.sqrt ((m n+2:ℕ):ℝ)) (Real.sqrt_pos.mpr (by positivity)).ne'
        let μ := P.map T
        tvDist μ ((gaussianReal 0 (3/2:ℝ).toNNReal).prod (μ.map Prod.snd))) atTop (𝓝 0) := by
  exact exists_tendsto_tvDist_rightEigenlinePrefixProduct_near_origin_of_sublinear
    m k z hk hWidth hBulk hA₀ hA hLower hUpper hEnergy j hj hArc
    (tendsto_arcLength_div_width_of_logSquared (fun n ↦ by positivity) hWidth hRate)

def ringScaledPrefixLogIncrement {L : ℕ} (W : ℝ) (j : Fin L) (y : RingIncrements L) : ℝ :=
  Real.sqrt W*ringNormalizedPrefixEval j y

theorem continuous_ringScaledPrefixLogIncrement {L : ℕ} (W : ℝ) (j : Fin L) :
    Continuous (ringScaledPrefixLogIncrement W j) :=
  (ringNormalizedPrefixEval j).continuous.const_mul _

set_option maxHeartbeats 6200000 in
theorem tendsto_tvDist_rightEigenlineScaledPrefixLogIncrement_near_origin_of_sublinear
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hBulk : ∀ n, ‖z n‖^2 ≤ 1-(1/2:ℝ))
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 ≤ A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (hEnergy : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*‖z n‖^2) atTop (𝓝 0))
    (j : ∀ n, Fin (k n+1)) (hj : ∀ n, 0 < (j n).val) (hArc : Tendsto (fun n ↦ (j n).val) atTop atTop)
    (hRate : Tendsto (fun n ↦ ((j n).val:ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦
      let P := (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements (k n+1)))
      tvDist (P.map (ringScaledPrefixLogIncrement ((m n+2:ℕ):ℝ) (j n))) (gaussianReal 0 (3/2:ℝ).toNNReal)) atTop (𝓝 0) := by
  obtain ⟨v,hV,_,_,_,hTV⟩ := exists_tendsto_tvDist_rightEigenlinePrefixProduct_near_origin_of_sublinear
    m k z hk hWidth hBulk hA₀ hA hLower hUpper hEnergy j hj hArc hRate
  refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ ?_) hTV
  let W : ℝ := (m n+2:ℕ)
  let L := k n+1
  let T := linearFunctionalSplit (ringNormalizedPrefixEval (j n)) (v n) (hV n).ne' (Real.sqrt W)
    (Real.sqrt_pos.mpr (by positivity)).ne'
  let P := (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements L))
  let μ := P.map T
  let γ := gaussianReal 0 (3/2:ℝ).toNNReal
  have hP : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff T.continuous.measurable.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (μ.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr hP
  have h := tvDist_map_le_of_measurable μ (γ.prod (μ.map Prod.snd)) measurable_fst
  rw [Measure.map_fst_prod,measure_univ,one_smul] at h
  change tvDist ((P.map T).map Prod.fst) γ ≤ _ at h
  rw [Measure.map_map measurable_fst T.continuous.measurable] at h
  exact h

theorem tendsto_tvDist_rightEigenlineScaledPrefixLogIncrement_near_origin
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hBulk : ∀ n, ‖z n‖^2 ≤ 1-(1/2:ℝ))
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 ≤ A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (hEnergy : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*‖z n‖^2) atTop (𝓝 0))
    (j : ∀ n, Fin (k n+1)) (hj : ∀ n, 0 < (j n).val) (hArc : Tendsto (fun n ↦ (j n).val) atTop atTop)
    (hRate : Tendsto (fun n ↦ ((j n).val:ℝ)*(Real.log ((m n+2:ℕ):ℝ))^2/((m n+2:ℕ):ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦
      let P := (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements (k n+1)))
      tvDist (P.map (ringScaledPrefixLogIncrement ((m n+2:ℕ):ℝ) (j n))) (gaussianReal 0 (3/2:ℝ).toNNReal)) atTop (𝓝 0) := by
  exact tendsto_tvDist_rightEigenlineScaledPrefixLogIncrement_near_origin_of_sublinear
    m k z hk hWidth hBulk hA₀ hA hLower hUpper hEnergy j hj hArc
    (tendsto_arcLength_div_width_of_logSquared (fun n ↦ by positivity) hWidth hRate)

end NHBandPoisson
