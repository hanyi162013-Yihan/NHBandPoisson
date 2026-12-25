module

public import NHBandPoisson.CrossoverScalarCubicCLT

/-! The scalar cubic central limit law is determined by the
limiting bulk parameter, and its variance varies continuously. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology NNReal ProbabilityTheory

namespace NHBandPoisson

def crossoverScalarCubicStatistic (L : ℕ) (q : ℝ) (x : Fin L → ℝ) : ℝ :=
  let e := (finRotate L).symm
  let y := crossoverFilteredInnovation e (Finset.range L) (crossoverScalarARWeight q L) x
  (Real.sqrt L)⁻¹*(∑ i, crossoverScalarActionCubic q (y (e i)) (y i))

theorem continuous_crossoverScalarCubicStatistic (L : ℕ) (q : ℝ) :
    Continuous (crossoverScalarCubicStatistic L q) := by
  unfold crossoverScalarCubicStatistic crossoverFilteredInnovation crossoverScalarActionCubic
  fun_prop

def crossoverScalarCubicChar (L : ℕ) (q t : ℝ) : ℂ :=
  charFun ((crossoverGaussianBlockLaw L).map (crossoverScalarCubicStatistic L q)) t

theorem exists_tendstoInDistribution_crossoverScalarCubicStatistic
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (q : ℕ → Icc (0:ℝ) (1-δ)) (q₀ : Icc (0:ℝ) (1-δ))
    (hq : Tendsto q atTop (𝓝 q₀)) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) :
    ∃ σ : ℝ≥0, TendstoInDistribution
      (fun n x ↦ crossoverScalarCubicStatistic (L n) (q n:ℝ) x) atTop (id : ℝ → ℝ)
      (fun n ↦ crossoverGaussianBlockLaw (L n)) (gaussianReal 0 σ) := by
  obtain ⟨σ,hσ⟩ := exists_tendstoInDistribution_crossoverScalarCubic hδ hδ₁
    q₀.property.1 q₀.property.2 (fun n ↦ (q n:ℝ)) (continuous_subtype_val.continuousAt.tendsto.comp hq)
    (Eventually.of_forall fun n ↦ (q n).property) L hL (fun _ _ ↦ 0)
  exact ⟨σ,by simpa only [crossoverScalarCubicStatistic,add_zero] using hσ⟩

def crossoverScalarCubicVariance {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (q : Icc (0:ℝ) (1-δ)) : ℝ≥0 :=
  Classical.choose (exists_tendstoInDistribution_crossoverScalarCubicStatistic hδ hδ₁
    (fun _ ↦ q) q tendsto_const_nhds id tendsto_id)

theorem tendstoInDistribution_crossoverScalarCubicStatistic_fixed
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (q : Icc (0:ℝ) (1-δ)) :
    TendstoInDistribution (fun n x ↦ crossoverScalarCubicStatistic n (q:ℝ) x) atTop (id : ℝ → ℝ)
      crossoverGaussianBlockLaw (gaussianReal 0 (crossoverScalarCubicVariance hδ hδ₁ q)) :=
  Classical.choose_spec (exists_tendstoInDistribution_crossoverScalarCubicStatistic hδ hδ₁
    (fun _ ↦ q) q tendsto_const_nhds id tendsto_id)

private theorem tendsto_crossoverNatHalf : Tendsto (fun n : ℕ ↦ n/2) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  exact (eventually_ge_atTop (2*k)).mono (fun n h ↦ by omega)

private theorem tendsto_crossoverInterleave {E : Type*} {f g : ℕ → E} {u : Filter E}
    (hf : Tendsto f atTop u) (hg : Tendsto g atTop u) :
    Tendsto (fun n : ℕ ↦ if n%2=0 then f (n/2) else g (n/2)) atTop u := by
  apply tendsto_iff_eventually.mpr
  intro S hS
  filter_upwards [(hf.comp tendsto_crossoverNatHalf).eventually hS,
    (hg.comp tendsto_crossoverNatHalf).eventually hS] with n hn hg'
  by_cases h : n%2=0
  · simpa only [ite_eq_left h,Function.comp_apply] using hn
  · simpa only [ite_eq_right h,Function.comp_apply] using hg'

set_option maxHeartbeats 1600000 in
theorem tendstoInDistribution_crossoverScalarCubicStatistic_of_varying_bulk
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (q : ℕ → Icc (0:ℝ) (1-δ)) (q₀ : Icc (0:ℝ) (1-δ))
    (hq : Tendsto q atTop (𝓝 q₀)) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) :
    TendstoInDistribution (fun n x ↦ crossoverScalarCubicStatistic (L n) (q n:ℝ) x) atTop (id : ℝ → ℝ)
      (fun n ↦ crossoverGaussianBlockLaw (L n)) (gaussianReal 0 (crossoverScalarCubicVariance hδ hδ₁ q₀)) := by
  let p (n : ℕ) := if n%2=0 then q (n/2) else q₀
  let N (n : ℕ) := if n%2=0 then L (n/2) else n/2
  have hp : Tendsto p atTop (𝓝 q₀) := tendsto_crossoverInterleave hq tendsto_const_nhds
  have hN : Tendsto N atTop atTop := tendsto_crossoverInterleave hL tendsto_id
  have hEven : Tendsto (fun n : ℕ ↦ 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by change n≤_; omega) tendsto_id
  have hOdd : Tendsto (fun n : ℕ ↦ 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by change n≤_; omega) tendsto_id
  have hpE (n : ℕ) : p (2*n)=q n := by
    simp only [p,show 2*n%2=0 by omega,ite_true,show 2*n/2=n by omega]
  have hpO (n : ℕ) : p (2*n+1)=q₀ := by
    unfold p
    exact ite_eq_right (by omega)
  have hNE (n : ℕ) : N (2*n)=L n := by
    simp only [N,show 2*n%2=0 by omega,ite_true,show 2*n/2=n by omega]
  have hNO (n : ℕ) : N (2*n+1)=n := by
    unfold N
    rw [ite_eq_right (by omega)]
    omega
  obtain ⟨σ,hσ⟩ := exists_tendstoInDistribution_crossoverScalarCubicStatistic hδ hδ₁ p q₀ hp N hN
  have hχ (t : ℝ) : Tendsto (fun n ↦ crossoverScalarCubicChar (N n) (p n:ℝ) t)
      atTop (𝓝 (charFun (gaussianReal 0 σ) t)) := by
    simpa only [crossoverScalarCubicChar,Measure.map_id] using hσ.tendsto_charFun t
  have hE : TendstoInDistribution (fun n x ↦ crossoverScalarCubicStatistic (L n) (q n:ℝ) x)
      atTop (id : ℝ → ℝ) (fun n ↦ crossoverGaussianBlockLaw (L n)) (gaussianReal 0 σ) := by
    apply TendstoInDistribution.of_tendsto_charFun
      (fun n ↦ (continuous_crossoverScalarCubicStatistic (L n) (q n:ℝ)).measurable.aemeasurable)
      measurable_id.aemeasurable
    intro t
    rw [Measure.map_id]
    change Tendsto (fun n ↦ crossoverScalarCubicChar (L n) (q n:ℝ) t) atTop (𝓝 (charFun (gaussianReal 0 σ) t))
    simpa only [Function.comp_def,hNE,hpE] using (hχ t).comp hEven
  have hO : TendstoInDistribution (fun n x ↦ crossoverScalarCubicStatistic n (q₀:ℝ) x)
      atTop (id : ℝ → ℝ) crossoverGaussianBlockLaw (gaussianReal 0 σ) := by
    apply TendstoInDistribution.of_tendsto_charFun
      (fun n ↦ (continuous_crossoverScalarCubicStatistic n (q₀:ℝ)).measurable.aemeasurable)
      measurable_id.aemeasurable
    intro t
    rw [Measure.map_id]
    change Tendsto (fun n ↦ crossoverScalarCubicChar n (q₀:ℝ) t) atTop (𝓝 (charFun (gaussianReal 0 σ) t))
    simpa only [Function.comp_def,hNO,hpO] using (hχ t).comp hOdd
  have he : gaussianReal 0 σ=gaussianReal 0 (crossoverScalarCubicVariance hδ hδ₁ q₀) := by
    simpa only [Measure.map_id] using tendstoInDistribution_unique _
      hO (tendstoInDistribution_crossoverScalarCubicStatistic_fixed hδ hδ₁ q₀)
  apply TendstoInDistribution.of_tendsto_charFun hE.forall_aemeasurable measurable_id.aemeasurable
  intro t
  simp only [Measure.map_id,← he]
  simpa only [Measure.map_id] using hE.tendsto_charFun t

private theorem charFun_gaussianReal_zero_one (v : ℝ≥0) :
    charFun (gaussianReal 0 v) 1 = (Real.exp (-(v:ℝ)/2):ℂ) := by
  rw [charFun_gaussianReal,Complex.ofReal_exp]
  congr 1
  norm_num
  ring

set_option maxHeartbeats 1750000 in
theorem continuous_crossoverScalarCubicVariance {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) :
    Continuous (crossoverScalarCubicVariance hδ hδ₁) := by
  apply continuous_iff_seqContinuous.mpr
  intro q q₀ hq
  let V := crossoverScalarCubicVariance hδ hδ₁
  let R (p : Icc (0:ℝ) (1-δ)) := Real.exp (-(V p:ℝ)/2)
  have hχ (p : Icc (0:ℝ) (1-δ)) :
      Tendsto (fun n ↦ crossoverScalarCubicChar n (p:ℝ) 1) atTop (𝓝 (R p:ℂ)) := by
    have h := (tendstoInDistribution_crossoverScalarCubicStatistic_fixed hδ hδ₁ p).tendsto_charFun 1
    simpa only [Measure.map_id,crossoverScalarCubicChar,charFun_gaussianReal_zero_one,R,V] using h
  have hNear (n : ℕ) : ∃ k ≥ n, dist (crossoverScalarCubicChar k (q n:ℝ) 1) (R (q n):ℂ)<1/(n+1:ℝ) := by
    have h := Metric.tendsto_nhds.mp (hχ (q n)) (1/(n+1:ℝ)) (by positivity)
    exact ((eventually_ge_atTop n).and h).exists
  choose L hL hErr using hNear
  have hLen : Tendsto L atTop atTop := tendsto_atTop_mono hL tendsto_id
  have hMov : Tendsto (fun n ↦ crossoverScalarCubicChar (L n) (q n:ℝ) 1) atTop (𝓝 (R q₀:ℂ)) := by
    have h := (tendstoInDistribution_crossoverScalarCubicStatistic_of_varying_bulk
      hδ hδ₁ q q₀ hq L hLen).tendsto_charFun 1
    simpa only [Measure.map_id,crossoverScalarCubicChar,charFun_gaussianReal_zero_one,R,V] using h
  have hErr' : Tendsto (fun n ↦ dist (crossoverScalarCubicChar (L n) (q n:ℝ) 1) (R (q n):ℂ)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hErr n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hR : Tendsto (fun n ↦ R (q n)) atTop (𝓝 (R q₀)) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp (tendsto_of_tendsto_of_dist hMov hErr')
    simpa only [Function.comp_def,Complex.ofReal_re] using h
  have hLog := ((Real.continuousAt_log (Real.exp_pos _).ne').tendsto.comp hR).const_mul (-2)
  apply NNReal.tendsto_coe.mp
  have he (p : Icc (0:ℝ) (1-δ)) : -2*Real.log (R p)=(V p:ℝ) := by
    unfold R
    rw [Real.log_exp]
    ring
  change Tendsto (fun n ↦ -2*Real.log (R (q n))) atTop (𝓝 (-2*Real.log (R q₀))) at hLog
  simpa only [Function.comp_apply,he] using hLog

end NHBandPoisson
