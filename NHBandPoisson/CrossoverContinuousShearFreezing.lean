module

public import NHBandPoisson.CrossoverComplexShearFreezingTail
public import NHBandPoisson.CrossoverRandomShearMesh
public import NHBandPoisson.TightContinuousPathLaws

/-! Tightness of the previous layer makes continuous matrix weights
uniformly approximable by step weights for the next Gaussian row. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "U[" k "]" => Fin k×Fin 2
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "E[" k "," l "]" => EuclideanSpace ℝ (J[l]×U[k])

private theorem exists_continuous_weight_modulus_on_compact
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {K : Set X} (hK : IsCompact K) {w : X×unitInterval→Y} (hw : Continuous w)
    {ε : ℝ} (hε : 0<ε) :
    ∃ d>0,∀ x∈K,∀ s t : unitInterval,dist s t<d→dist (w (x,s)) (w (x,t))<ε := by
  obtain ⟨d,hd,H⟩ := Metric.uniformContinuousOn_iff.mp
    ((hK.prod (isCompact_univ (X:=unitInterval))).uniformContinuousOn_of_continuous hw.continuousOn) ε hε
  refine ⟨d,hd,fun x hx s t hst ↦ H (x,s) ⟨hx,mem_univ _⟩ (x,t) ⟨hx,mem_univ _⟩ ?_⟩
  rwa [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]

set_option maxHeartbeats 6500000 in
theorem eventually_crossoverContinuousShear_freezing_tail
    {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X]
    (k : ℕ) (μ : ℕ→ProbabilityMeasure X) {μ₀ : ProbabilityMeasure X}
    (hμ : Tendsto μ atTop (𝓝 μ₀))
    (w : X×unitInterval→M[k]) (hw : Continuous w)
    (l : ℕ→ℕ) (q W : ℕ→ℝ) {δ R : ℝ} (hδ : 0<δ)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hW : ∀ n,0<W n)
    (hR : ∀ᶠ n in atTop,(l n+1:ℝ)/W n≤R)
    (s : (n : ℕ)→J[l n]→unitInterval) (t : ℕ→(n : ℕ)→J[l n]→unitInterval)
    (hMesh : ∀ d>0,∀ᶠ m in atTop,∀ᶠ n in atTop,∀ i,dist (s n i) (t m n i)<d) :
    let ν (n : ℕ) := multivariateGaussian (0:E[k,l n])
      (crossoverCyclicProperComplexDriverCovariance k (l n) (q n) (W n))
    let T (n : ℕ) (r : J[l n]→unitInterval) (x : X×E[k,l n]) :=
      crossoverGaussianBlockPrefixPath
        (fun i ↦ gaussianComplexMatrixRealification (w (x.1,r i))ᴴ) x.2
    ∀ ε>0,∀ η>0,∀ᶠ m in atTop,∀ᶠ n in atTop,
      ((μ n:Measure X).prod (ν n)).real {x | ε<dist (T n (s n) x) (T n (t m n) x)}≤η := by
  intro ν T ε hε η hη
  obtain ⟨C,hC,H⟩ := exists_crossoverCyclicComplexShear_freezing_tail k hδ
  let S := range μ
  have hS : IsCompact (closure S) := by
    have h := hμ.isCompact_insert_range
    exact h.of_isClosed_subset isClosed_closure
      (closure_minimal (subset_insert _ _) h.isClosed)
  have hTight := isTightMeasureSet_of_isCompact_closure hS
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hTight
  obtain ⟨K,hK,hMass⟩ := hTight (ENNReal.ofReal (η/2)) (ENNReal.ofReal_pos.mpr (half_pos hη))
  have hTail (n : ℕ) : (μ n:Measure X).real Kᶜ≤η/2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hMass (μ n:Measure X) ⟨μ n,mem_range_self n,rfl⟩)
    rwa [ENNReal.toReal_ofReal (half_pos hη).le] at h
  have hScale : Tendsto (fun a : ℝ ↦ C*(a*Real.sqrt R)^4/ε^4) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun a : ℝ ↦ C*(a*Real.sqrt R)^4/ε^4) := by fun_prop
    have h : Tendsto (fun a : ℝ ↦ C*(a*Real.sqrt R)^4/ε^4) (𝓝[>] (0:ℝ))
        (𝓝 (C*((0:ℝ)*Real.sqrt R)^4/ε^4)) :=
      hc.continuousAt.continuousWithinAt (s:=Ioi (0:ℝ)) (x:=0)
    simpa only [zero_mul,mul_zero,zero_pow (by decide : 4≠0),zero_div] using h
  obtain ⟨a,ha,haSmall⟩ : ∃ a>0,C*(a*Real.sqrt R)^4/ε^4<η/2 := by
    have hNear := hScale.eventually (gt_mem_nhds (half_pos hη))
    have hSide : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ),0<a := self_mem_nhdsWithin
    obtain ⟨a,ha,hSmall⟩ := (hSide.and hNear).exists
    exact ⟨a,ha,hSmall⟩
  obtain ⟨d,hd,hMod⟩ := exists_continuous_weight_modulus_on_compact hK hw ha
  filter_upwards [hMesh d hd] with m hm
  filter_upwards [hm,hR] with n hn hRatio
  let b (x : X) (i : J[l n]) := w (x,s n i)
  let c (x : X) (i : J[l n]) := w (x,t m n i)
  have hb : Measurable b := measurable_pi_iff.mpr fun i ↦
    (hw.comp (continuous_id.prodMk continuous_const)).measurable
  have hc : Measurable c := measurable_pi_iff.mpr fun i ↦
    (hw.comp (continuous_id.prodMk continuous_const)).measurable
  have hApprox (x : X) (hx : x∈K) (i : J[l n]) (a₁ a₂ : Fin k) :
      ‖b x i a₁ a₂-c x i a₁ a₂‖≤a := by
    have h := hMod x hx (s n i) (t m n i) (hn i)
    change dist (b x i) (c x i)<a at h
    rw [dist_eq_norm] at h
    exact (Matrix.norm_entry_le_entrywise_sup_norm (b x i-c x i)).trans h.le
  have hBound := @H X _ (μ n:Measure X) (by infer_instance) (l n) (q n) (W n)
    (hq n) (hBulk n) (hW n) b c hb hc K hK.isClosed.measurableSet a ε ha hε hApprox
  refine hBound.trans ?_
  have hErr : C*(a*Real.sqrt ((l n+1:ℝ)/W n))^4/ε^4≤η/2 := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC.le) (pow_nonneg hε.le _)).trans haSmall.le
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hRatio) ha.le) _
  exact (add_le_add (hTail n) hErr).trans_eq (add_halves η)

end NHBandPoisson
