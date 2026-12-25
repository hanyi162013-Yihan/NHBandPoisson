module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Non-identically distributed independent bounded observations
satisfy the strong law after centering by their separate means. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped Topology ENNReal NNReal BigOperators

namespace NHBandPoisson

variable {Ω : Type*} [MeasurableSpace Ω]

def centeredAverage (μ : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n,(X i ω-(∫ ξ,X i ξ ∂μ)))/(n:ℝ)

set_option maxHeartbeats 2000000 in
theorem measureReal_centeredAverage_abs_ge_le
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hX : ∀ i,Measurable (X i)) (hIn : ∀ i ω,X i ω ∈ Icc (0:ℝ) 1)
    (hindep : iIndepFun X μ) {ε : ℝ} (hε : 0<ε) (n : ℕ) :
    μ.real {ω | ε≤|centeredAverage μ X n ω|}≤2*(Real.exp (-2*ε^2))^n := by
  by_cases hn₀ : n=0
  · have hE : {ω | ε≤|centeredAverage μ X n ω|}=∅ := by
      ext ω
      simp [centeredAverage,hn₀,not_le.mpr hε]
    rw [hE,measureReal_empty,hn₀,pow_zero,mul_one]
    norm_num
  have hn : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn₀
  let m (i : ℕ) := ∫ ω,X i ω ∂μ
  let Y (i : ℕ) (ω : Ω) := X i ω-m i
  let Z (i : ℕ) (ω : Ω) := -Y i ω
  let σ : ℝ≥0 := 1/4
  have hY : iIndepFun Y μ := hindep.comp (fun i x ↦ x-m i)
    (fun _ ↦ measurable_id.sub_const _)
  have hZ : iIndepFun Z μ := hY.comp (fun _ x ↦ -x) (fun _ ↦ measurable_id.neg)
  have hYG (i : ℕ) : HasSubgaussianMGF (Y i) σ μ := by
    have h := hasSubgaussianMGF_of_mem_Icc (μ:=μ) (hX i).aemeasurable (Eventually.of_forall (hIn i))
    convert h using 1
    norm_num [σ]
  have hZG (i : ℕ) : HasSubgaussianMGF (Z i) σ μ := (hYG i).neg
  let A := {ω | ε*(n:ℝ)≤∑ i∈Finset.range n,Y i ω}
  let B := {ω | ε*(n:ℝ)≤∑ i∈Finset.range n,Z i ω}
  have hSub : {ω | ε≤|centeredAverage μ X n ω|}⊆A∪B := by
    intro ω hω
    have h : ε≤|(∑ i∈Finset.range n,Y i ω)/(n:ℝ)| := hω
    rw [abs_div,abs_of_pos hn] at h
    have h' := (le_div_iff₀ hn).mp h
    rcases le_abs.mp h' with hi | hi
    · exact Or.inl hi
    · right
      change ε*(n:ℝ)≤∑ i∈Finset.range n,-Y i ω
      rw [Finset.sum_neg_distrib]
      exact hi
  have hA := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hY
    (c:=σ) (n:=n) (fun i _ ↦ hYG i) (mul_nonneg hε.le hn.le)
  have hB := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hZ
    (c:=σ) (n:=n) (fun i _ ↦ hZG i) (mul_nonneg hε.le hn.le)
  have he : Real.exp (-(ε*(n:ℝ))^2/(2*(n:ℝ)*(σ:ℝ))) = (Real.exp (-2*ε^2))^n := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num [σ]
    field_simp [hn.ne']
    ring
  change μ.real A≤_ at hA
  change μ.real B≤_ at hB
  rw [he] at hA hB
  calc
    _≤μ.real (A∪B) := measureReal_mono hSub (measure_ne_top _ _)
    _≤μ.real A+μ.real B := measureReal_union_le A B
    _≤(Real.exp (-2*ε^2))^n+(Real.exp (-2*ε^2))^n := add_le_add hA hB
    _=_ := by ring

theorem ae_tendsto_centeredAverage_of_iIndepFun
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hX : ∀ i,Measurable (X i)) (hIn : ∀ i ω,X i ω ∈ Icc (0:ℝ) 1)
    (hindep : iIndepFun X μ) :
    ∀ᵐ ω ∂μ,Tendsto (fun n ↦ centeredAverage μ X n ω) atTop (𝓝 0) := by
  let e (j : ℕ) := (1/2:ℝ)^j
  have he (j : ℕ) : 0<e j := by unfold e; positivity
  have he₀ : Tendsto e atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hAE (j : ℕ) : ∀ᵐ ω ∂μ,∀ᶠ n in atTop,|centeredAverage μ X n ω|<e j := by
    let E (n : ℕ) := {ω | e j≤|centeredAverage μ X n ω|}
    let q := Real.exp (-2*(e j)^2)
    have hq₀ : 0≤q := Real.exp_nonneg _
    have hq₁ : q<1 := Real.exp_lt_one_iff.mpr (by nlinarith only [sq_pos_of_pos (he j)])
    have hSum : Summable (fun n : ℕ ↦ 2*q^n) := (summable_geometric_of_lt_one hq₀ hq₁).mul_left 2
    have hLe n : μ (E n)≤ENNReal.ofReal (2*q^n) := by
      have h := ENNReal.ofReal_le_ofReal (measureReal_centeredAverage_abs_ge_le μ X hX hIn hindep (he j) n)
      simpa only [E,q,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using h
    have hFin : (∑' n,μ (E n))≠∞ := ne_top_of_le_ne_top hSum.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hLe)
    filter_upwards [ae_eventually_notMem hFin] with ω hω
    exact hω.mono fun n hn ↦ lt_of_not_ge hn
  filter_upwards [ae_all_iff.mpr hAE] with ω hω
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨j,hj⟩ := ((tendsto_order.mp he₀).2 ε hε).exists
  filter_upwards [hω j] with n hn
  simpa only [Real.dist_eq,sub_zero] using hn.trans hj

theorem ae_tendsto_centeredAverage_of_iIndepFun_norm_le
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hX : ∀ i,Measurable (X i)) {B : ℝ} (hB : 0<B)
    (hBound : ∀ i ω,‖X i ω‖≤B) (hindep : iIndepFun X μ) :
    ∀ᵐ ω ∂μ,Tendsto (fun n ↦ centeredAverage μ X n ω) atTop (𝓝 0) := by
  let Y (i : ℕ) (ω : Ω) := (X i ω+B)/(2*B)
  have hX' (i : ℕ) : Integrable (X i) μ :=
    Integrable.of_bound (hX i).aestronglyMeasurable B (ae_of_all _ (hBound i))
  have hY (i : ℕ) : Measurable (Y i) := ((hX i).add_const B).div_const _
  have hInd : iIndepFun Y μ := hindep.comp (fun _ w ↦ (w+B)/(2*B))
    (fun _ ↦ (measurable_id.add_const B).div_const _)
  have h₂ : 0<2*B := by positivity
  have hIn (i : ℕ) (ω : Ω) : Y i ω∈Icc (0:ℝ) 1 := by
    have hAbs : |X i ω|≤B := by simpa only [Real.norm_eq_abs] using hBound i ω
    obtain ⟨hL,hU⟩ := abs_le.mp hAbs
    exact ⟨div_nonneg (by linarith) h₂.le,(div_le_one₀ h₂).mpr (by linarith)⟩
  have hM i : (∫ ω,Y i ω ∂μ) = ((∫ ω,X i ω ∂μ)+B)/(2*B) := by
    unfold Y
    rw [integral_div,integral_add (hX' i) (integrable_const B)]
    simp
  have hCenter (i : ℕ) (ω : Ω) : X i ω-(∫ ξ,X i ξ ∂μ)=
      (2*B)*(Y i ω-(∫ ξ,Y i ξ ∂μ)) := by
    rw [hM]
    unfold Y
    field_simp
    ring
  filter_upwards [ae_tendsto_centeredAverage_of_iIndepFun μ Y hY hIn hInd] with ω hω
  have h := hω.const_mul (2*B)
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun n ↦ ?_)
  unfold centeredAverage
  simp_rw [hCenter]
  rw [← Finset.mul_sum,mul_div_assoc]

end NHBandPoisson
