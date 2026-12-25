module

public import NHBandPoisson.CriticalRingEigenlinePrefixLimit
public import NHBandPoisson.FlatScoreLinearFunctionalCovariance
public import NHBandPoisson.RingLinearFunctionalGaussianLimit
public import NHBandPoisson.RingNormalizedPrefixCovariance

/-! The log masses at finitely many positive mesoscopic times have a
joint Gaussian limit. Each coordinate here uses its own arc length
for normalization, so all limiting variances are 3/2. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix NNReal Topology

namespace NHBandPoisson

variable {ι : Type*} [Fintype ι]

def normalizedMesoscopicCovariance (t : ι → ℝ) : Matrix ι ι ℝ :=
  fun i a ↦ (3/2)*min (t i) (t a)/(Real.sqrt (t i)*Real.sqrt (t a))

omit [Fintype ι] in
theorem normalizedMesoscopicCovariance_diag (t : ι → ℝ) (i : ι) (ht : 0 < t i) :
    normalizedMesoscopicCovariance t i i = 3/2 := by
  unfold normalizedMesoscopicCovariance
  rw [min_self,Real.mul_self_sqrt ht.le]
  field_simp [ht.ne']

def ringScaledPrefixLogIncrementVector {L : ℕ} (W : ℝ)
    (j : ι → Fin L) : RingIncrements L → EuclideanSpace ℝ ι :=
  ringScaledLinearFunctionalVector (Real.sqrt W) (fun i ↦ ringNormalizedPrefixEval (j i))

omit [Fintype ι] in
theorem continuous_ringScaledPrefixLogIncrementVector {L : ℕ} (W : ℝ) (j : ι → Fin L) :
    Continuous (ringScaledPrefixLogIncrementVector W j) :=
  continuous_ringScaledLinearFunctionalVector _ _

theorem normalizedPrefixBridge_rescale {L : ℕ} (j k : Fin L) {u a : ℝ} (hu : 0 < u) :
    let x := (j.val:ℝ)/u
    let y := (k.val:ℝ)/u
    ((min j.val k.val:ℝ)-(j.val:ℝ)*(k.val:ℝ)/(L:ℝ))/
      (a*(Real.sqrt (j.val:ℝ)*Real.sqrt (k.val:ℝ))) =
      (min x y-x*y*(u/(L:ℝ)))/(a*(Real.sqrt x*Real.sqrt y)) := by
  dsimp only
  rw [min_div_div_right hu.le,Real.sqrt_div (Nat.cast_nonneg j.val),
    Real.sqrt_div (Nat.cast_nonneg k.val),
    div_mul_div_comm (Real.sqrt (j.val:ℝ)) (Real.sqrt u) (Real.sqrt (k.val:ℝ)) (Real.sqrt u),
    Real.mul_self_sqrt hu.le]
  have hU : a*(Real.sqrt (j.val:ℝ)*Real.sqrt (k.val:ℝ)/u) =
      (a*(Real.sqrt (j.val:ℝ)*Real.sqrt (k.val:ℝ)))/u := by ring
  have hN : (min j.val k.val:ℝ)/u-(j.val:ℝ)/u*((k.val:ℝ)/u)*(u/(L:ℝ)) =
      ((min j.val k.val:ℝ)-(j.val:ℝ)*(k.val:ℝ)/(L:ℝ))/u := by
    field_simp [hu.ne',show (L:ℝ) ≠ 0 from (Nat.cast_pos.mpr j.pos).ne']
  rw [hU,hN,div_div_div_cancel_right₀ hu.ne']

set_option maxHeartbeats 12500000 in
theorem exists_rightEigenlinePrefixVectorGaussianSplits_near_origin [DecidableEq ι]
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hBulk : ∀ n, ‖z n‖^2 ≤ 1-(1/2:ℝ))
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 ≤ A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (hEnergy : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*‖z n‖^2) atTop (𝓝 0))
    (b : ℕ → ℕ) (hb : ∀ n, 0 < b n) (hBlock : Tendsto b atTop atTop)
    (hRate : Tendsto (fun n ↦ (b n:ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0))
    (j : ∀ n, ι → Fin (k n+1)) (hj : ∀ n i, 0 < (j n i).val) (hShort : ∀ n i, (j n i).val ≤ b n)
    (t : ι → ℝ) (ht : ∀ i, 0 < t i)
    (hTime : ∀ i, Tendsto (fun n ↦ ((j n i).val:ℝ)/(b n:ℝ)) atTop (𝓝 (t i))) :
    ∃ (v : ι → ∀ n, RingIncrements (k n+1))
      (hV : ∀ i n, 0 < ringNormalizedPrefixEval (j n i) (v i n)),
      (∀ i n, (∑ a, |(v i n).val a|) ≤ 18*Real.sqrt ((j n i).val:ℝ)) ∧
      (normalizedMesoscopicCovariance t).PosSemidef ∧
      (∀ i a, Tendsto (fun n ↦ ringNormalizedPrefixEval (j n a) (v i n))
        atTop (𝓝 (normalizedMesoscopicCovariance t i a))) ∧
      ∀ i, Tendsto (fun n ↦
        let c := Real.sqrt ((m n+2:ℕ):ℝ)
        let T := linearFunctionalSplit (ringNormalizedPrefixEval (j n i)) (v i n) (hV i n).ne'
          c (Real.sqrt_pos.mpr (by positivity)).ne'
        let μ := (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements (k n+1))).map T
        tvDist μ ((gaussianReal 0 (3/2:ℝ).toNNReal).prod (μ.map Prod.snd))) atTop (𝓝 0) := by
  let W (n : ℕ) : ℝ := (m n+2:ℕ)
  let L (n : ℕ) := k n+1
  let q (n : ℕ) := ‖z n‖^2
  let d (n : ℕ) (i : ι) : ℝ := (j n i).val
  let S := normalizedMesoscopicCovariance t
  let F (n : ℕ) (i : ι) := ringNormalizedPrefixEval (j n i)
  have hW (n : ℕ) : 0 < W n := by dsimp [W]; positivity
  have hB (n : ℕ) : 0 < (b n:ℝ) := Nat.cast_pos.mpr (hb n)
  have hq (n : ℕ) : 0 ≤ q n := sq_nonneg _
  have hqLim : Tendsto q atTop (𝓝 0) := by
    refine squeeze_zero hq (fun n ↦ ?_) hEnergy
    exact le_mul_of_one_le_left (hq n) (by exact_mod_cast Nat.succ_pos (k n))
  have hd (i : ι) : Tendsto (fun n ↦ d n i) atTop atTop := by
    refine (Filter.Tendsto.pos_mul_atTop (ht i) (hTime i) (tendsto_natCast_atTop_atTop.comp hBlock)).congr
      (fun n ↦ div_mul_cancel₀ (d n i) (hB n).ne')
  have hArc (i : ι) : Tendsto (fun n ↦ (j n i).val) atTop atTop :=
    (tendsto_natCast_atTop_iff (R := ℝ)).mp (hd i)
  have hRate₀ (i : ι) : Tendsto (fun n ↦ d n i/W n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ by positivity [hW n]) (fun n ↦ ?_) hRate
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hShort n i)) (hW n).le
  choose v hV hRep hNorm _ hTV using fun i : ι ↦
    exists_tendsto_tvDist_rightEigenlinePrefixProduct_near_origin_of_sublinear
      m k z hk hWidth hBulk hA₀ hA hLower hUpper hEnergy (fun n ↦ j n i) (fun n ↦ hj n i) (hArc i) (hRate₀ i)
  have hFrac : Tendsto (fun n ↦ (b n:ℝ)/(L n:ℝ)) atTop (𝓝 0) := by
    have h := hRate.div_const A₀
    rw [zero_div] at h
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (hB n).le (Nat.cast_nonneg _)) ?_ h
    filter_upwards [hLower] with n hn
    have hWL := (le_div_iff₀ (hW n)).mp hn
    rw [div_div]
    exact div_le_div_of_nonneg_left (hB n).le (mul_pos (hW n) hA₀) (by rwa [mul_comm])
  have hCov (i a : ι) : Tendsto (fun n ↦ F n a (v i n)) atTop (𝓝 (S i a)) := by
    let B (n : ℕ) := ((min (j n a).val (j n i).val:ℝ)-d n a*d n i/(L n:ℝ))/
      (2*(1-q n)/3*(Real.sqrt (d n a)*Real.sqrt (d n i)))
    have hRef : Tendsto B atTop (𝓝 (S i a)) := by
      have hNumer := ((hTime a).min (hTime i)).sub (((hTime a).mul (hTime i)).mul hFrac)
      have hFactor := ((hqLim.const_sub 1).const_mul 2).div_const 3
      have hDenom := hFactor.mul (((Real.continuous_sqrt.tendsto _).comp (hTime a)).mul
        ((Real.continuous_sqrt.tendsto _).comp (hTime i)))
      have hDenom₀ : (2*(1-(0:ℝ))/3)*(Real.sqrt (t a)*Real.sqrt (t i)) ≠ 0 := by
        have ha := Real.sqrt_pos.mpr (ht a)
        have hi := Real.sqrt_pos.mpr (ht i)
        positivity
      have h := (hNumer.div hDenom hDenom₀).congr fun n ↦
        (normalizedPrefixBridge_rescale (j n a) (j n i) (a := 2*(1-q n)/3) (hB n)).symm
      convert h using 1
      unfold S normalizedMesoscopicCovariance
      rw [min_comm (t i),mul_comm (Real.sqrt (t i))]
      norm_num
      ring
    have hErr : Tendsto (fun n ↦ 6/(Real.sqrt (d n a)*Real.sqrt (d n i))) atTop (𝓝 0) := by
      have ha := Real.tendsto_sqrt_atTop.comp (hd a)
      have hi := Real.tendsto_sqrt_atTop.comp (hd i)
      have hMul : Tendsto (fun n ↦ Real.sqrt (d n a)*Real.sqrt (d n i)) atTop atTop := by
        refine tendsto_atTop_mono' atTop ?_ ha
        filter_upwards [hi.eventually_ge_atTop (1:ℝ)] with n hn
        exact le_mul_of_one_le_right (Real.sqrt_nonneg _) hn
      have h := tendsto_inv_atTop_zero.comp hMul
      simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using h.const_mul (6:ℝ)
    have hDiff : Tendsto (fun n ↦ |F n a (v i n)-B n|) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ abs_normalizedPrefixCovariance_sub_bridgeKernel
        (j n a) (j n i) (hj n a) (hj n i) (hq n) (hBulk n) (v i n) (hRep i n)) hErr
    have hE : Tendsto (fun n ↦ F n a (v i n)-B n) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      simpa only [Real.dist_eq,sub_zero,abs_abs] using Metric.tendsto_nhds.mp hDiff ε hε
    have h := hE.add hRef
    rw [zero_add] at h
    exact h.congr fun n ↦ sub_add_cancel _ _
  have hS : S.PosSemidef := posSemidef_of_tendsto_matrix_entries (fun n i a ↦ F n a (v i n))
    (fun n ↦ posSemidef_flatScoreLinearFunctionalCovariance (hq n) (hBulk n) (F n)
      (fun i ↦ v i n) (fun i ↦ hRep i n)) S hCov
  exact ⟨v,hV,hNorm,hS,hCov,hTV⟩

set_option maxHeartbeats 12500000 in
theorem tendsto_rightEigenlineScaledPrefixLogIncrementVector_near_origin [DecidableEq ι]
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hBulk : ∀ n, ‖z n‖^2 ≤ 1-(1/2:ℝ))
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 ≤ A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (hEnergy : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*‖z n‖^2) atTop (𝓝 0))
    (b : ℕ → ℕ) (hb : ∀ n, 0 < b n) (hBlock : Tendsto b atTop atTop)
    (hRate : Tendsto (fun n ↦ (b n:ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0))
    (j : ∀ n, ι → Fin (k n+1)) (hj : ∀ n i, 0 < (j n i).val) (hShort : ∀ n i, (j n i).val ≤ b n)
    (t : ι → ℝ) (ht : ∀ i, 0 < t i)
    (hTime : ∀ i, Tendsto (fun n ↦ ((j n i).val:ℝ)/(b n:ℝ)) atTop (𝓝 (t i))) :
    (normalizedMesoscopicCovariance t).PosSemidef ∧
      Tendsto (fun n ↦ (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
        (ringScaledPrefixLogIncrementVector ((m n+2:ℕ):ℝ) (j n)))
        atTop (𝓝 (centeredMultivariateGaussianProbability (normalizedMesoscopicCovariance t))) := by
  obtain ⟨v,hV,_,hS,hCov,hTV⟩ := exists_rightEigenlinePrefixVectorGaussianSplits_near_origin
    m k z hk hWidth hBulk hA₀ hA hLower hUpper hEnergy b hb hBlock hRate j hj hShort t ht hTime
  refine ⟨hS,?_⟩
  exact tendsto_multivariateGaussian_of_ringLinearFunctionalProducts (fun n ↦ k n+1)
    (fun n ↦ Real.sqrt ((m n+2:ℕ):ℝ)) (fun _ ↦ Real.sqrt_pos.mpr (by positivity))
    (fun n ↦ rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n))
    (fun n i ↦ ringNormalizedPrefixEval (j n i)) v hV
    (3/2) (by norm_num) (normalizedMesoscopicCovariance t) hS
    (fun i ↦ normalizedMesoscopicCovariance_diag t i (ht i)) hCov hTV

end NHBandPoisson
