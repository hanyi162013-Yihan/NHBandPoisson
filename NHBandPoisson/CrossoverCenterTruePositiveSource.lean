module

public import NHBandPoisson.CrossoverSourcePositiveActualCost
public import NHBandPoisson.CrossoverTrueFrameHeightTight
public import NHBandPoisson.CrossoverCenterPhysicalChartComplement

/-! The positive source action can be read from the continuum frame
under the true tangent law on the centered shrinking chart. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.L2Operator BoundedContinuousFunction

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "X[" k "]" => (C(unitInterval,F[k]→ℝ)×C(unitInterval,F[k]→F[k]→ℂ))
local notation "U[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "V[" k "," l "]" => (Fin (l+1) × (F[k] × F[k]) → ℝ)

set_option maxHeartbeats 3200000 in
theorem exists_crossoverCenterTruePositivePath_compact
    (k : ℕ) (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop) (hW : ∀ n, 0 < W n)
    (hWidth : Tendsto (fun n ↦ (W n : ℝ)) atTop atTop) {τ : ℝ} (hτ : 0 < τ)
    (hTime : Tendsto (fun n ↦ (l n+1 : ℝ)/(W n : ℝ)) atTop (𝓝 τ)) {p : ℝ} (hp : 0 < p) :
    let Q n := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0
    ∃ K : Set X[k], IsCompact K ∧
      ∀ᶠ n in atTop, Q n {x | crossoverClosedTangentStatePath (k+1) (l n) x ∉ K} ≤ ENNReal.ofReal p := by
  classical
  intro Q
  obtain ⟨F₀,_,hT⟩ := exists_tendsto_integral_ginibreFrameNormalizedTruePath k (fun _ ↦ 0)
    (q₀ := 0) (δ := 1) le_rfl zero_lt_one le_rfl (fun _ ↦ le_rfl) (fun _ ↦ by norm_num)
    tendsto_const_nhds l W hL hW hWidth hτ hTime
  obtain ⟨m,hm,hMass⟩ := exists_tendsto_ginibreFrameTrueTangentMeasure_univ k (fun _ ↦ 0)
    (q₀ := 0) (δ := 1) le_rfl zero_lt_one le_rfl (fun _ ↦ le_rfl) (fun _ ↦ by norm_num)
    tendsto_const_nhds l W hL hW hWidth hτ hTime
  let P n := crossoverClosedTangentStatePath (k+1) (l n)
  have hP (n : ℕ) : Measurable (P n) := measurable_crossoverClosedTangentStatePath _ _
  have hProb : ∀ᶠ n in atTop, IsProbabilityMeasure (Q n) := by
    filter_upwards [hMass.eventually_const_lt (ENNReal.ofReal_pos.mpr hm),
      hMass.eventually_lt_const ENNReal.ofReal_lt_top] with n hn h₁
    exact isProbabilityMeasure_ginibreFrameNormalizedTrueTangentMeasure hn.ne' h₁.ne
  let μ n : ProbabilityMeasure X[k] := if hn : IsProbabilityMeasure (Q n) then
    ProbabilityMeasure.map (⟨Q n,hn⟩ : ProbabilityMeasure U[k,l n]) (P n) else F₀
  have hWeak : Tendsto μ atTop (𝓝 F₀) := by
    apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr
    intro f
    apply (hT f).congr'
    filter_upwards [hProb] with n hn
    simp only [μ,dite_eq_left hn]
    exact (integral_map (hP n).aemeasurable f.continuous.measurable.aestronglyMeasurable).symm
  have hTight := isTightMeasureSet_of_isCompact_closure hWeak.isCompact_insert_range.closure
  obtain ⟨K,hK,hTail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hTight
    (ENNReal.ofReal p) (ENNReal.ofReal_pos.mpr hp)
  refine ⟨K,hK,?_⟩
  filter_upwards [hProb] with n hn
  have h := hTail (μ n : Measure X[k]) ⟨μ n,mem_insert_of_mem _ (mem_range_self n),rfl⟩
  simp only [μ,dite_eq_left hn] at h
  change (Q n) (P n ⁻¹' Kᶜ) ≤ _
  rw [← Measure.map_apply (hP n) hK.isClosed.measurableSet.compl]
  exact h

set_option maxHeartbeats 5200000 in
theorem tendsto_measure_crossoverCenterTruePositiveCost_sub
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (ν : ∀ n, Measure (Ω n)) [∀ n, SFinite (ν n)]
    {M₀ : ℝ≥0∞} (hM₀ : M₀ ≠ ⊤) (hMass : ∀ᶠ n in atTop, ν n univ ≤ M₀)
    (k : ℕ) (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop) (hW : ∀ n, 0 < W n)
    (hWidth : Tendsto (fun n ↦ (W n : ℝ)) atTop atTop) {τ : ℝ} (hτ : 0 < τ)
    (hTime : Tendsto (fun n ↦ (l n+1 : ℝ)/(W n : ℝ)) atTop (𝓝 τ))
    (Z : ∀ n, Ω n → V[k,l n]) (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 0))
    (A : ℕ → M[k]) (A₀ : M[k]) (hA : Tendsto A atTop (𝓝 A₀)) :
    let Q n := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0
    let μ n := (ν n).prod (Q n)
    Tendsto (fun n ↦ μ n (crossoverCenterPhysicalChartComplement
      (fun z : Ω n × U[k,l n] ↦ Z n z.1)
      (fun z ↦ ginibreFrameQuadraticReadout z.2) (s n))) atTop (𝓝 0) →
    ∀ ε > 0, Tendsto (fun n ↦ μ n {z | ε < |crossoverSourcePositiveFiniteCost (W n) (A n) z.2 -
      crossoverSourcePositiveContinuumCost A₀ (crossoverClosedTangentStatePath (k+1) (l n) z.2)|})
      atTop (𝓝 0) := by
  intro Q μ hChart ε hε
  let : ∀ n, IsFiniteMeasure (Q n) :=
    fun n ↦ ⟨(ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _).trans_lt ENNReal.one_lt_top⟩
  refine ENNReal.tendsto_nhds_zero.2 fun d hd ↦ ?_
  have hd₃ : 0 < d/3 := ENNReal.div_pos hd.ne' (by norm_num)
  obtain ⟨p,hp,hBudget⟩ : ∃ p : ℝ, 0 < p ∧ M₀ * ENNReal.ofReal p ≤ d/3 := by
    obtain ⟨e,_,he,hLt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hd₃
    have : 0 < e := ENNReal.ofReal_pos.mp he
    let p := e/(M₀.toReal+1)
    refine ⟨p,by unfold p; positivity,?_⟩
    rw [← ENNReal.ofReal_toReal hM₀, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    refine (ENNReal.ofReal_le_ofReal ?_).trans hLt.le
    calc
      _ ≤ (M₀.toReal+1)*p := mul_le_mul_of_nonneg_right (by linarith) (by unfold p; positivity)
      _ = e := by unfold p; field_simp
  obtain ⟨K,hK,hKT⟩ := exists_crossoverCenterTruePositivePath_compact k l W hL hW hWidth hτ hTime hp
  obtain ⟨B,hB,hBT⟩ := exists_trueFrame_anchoredPrefix_height_tube k (fun _ ↦ 0)
    (q₀ := 0) (δ := 1) le_rfl zero_lt_one le_rfl (fun _ ↦ le_rfl) (fun _ ↦ by norm_num)
    tendsto_const_nhds l W hL hW hWidth hτ hTime hp
  let J := insert A₀ (range A)
  have hJ : IsCompact J := hA.isCompact_insert_range
  obtain ⟨r,hr,hFin⟩ := exists_eventually_crossoverSourcePositiveFiniteCost_sub_le_on_compact_joint
    K hK J hJ hB (half_pos hε)
  let H (z : M[k] × X[k]) := crossoverSourcePositiveContinuumCost z.1 z.2
  have hH : Continuous H := continuous_crossoverSourcePositiveContinuumCost_joint
  have hUniform := (hJ.prod hK).uniformContinuousOn_of_continuous hH.continuousOn
  obtain ⟨δ,hδ,hClose⟩ := Metric.uniformContinuousOn_iff.mp hUniform (ε/2) (half_pos hε)
  have hNear := Metric.tendsto_nhds.mp hA δ hδ
  have hCh := ENNReal.tendsto_nhds_zero.1 hChart (d/3) hd₃
  filter_upwards [hMass,hKT,hBT,hL.eventually hFin,hs.eventually_le_const hr,hNear,hCh]
    with n hMn hKn hBn hFn hSn hN hCn
  let R := crossoverClosedTangentStatePath (k+1) (l n)
  let E : Set U[k,l n] := {x | R x ∉ K}
  let G : Set U[k,l n] := {x | ∃ i, B < max ‖ginibreFrameAnchoredPrefix x i‖
    ‖(ginibreFrameAnchoredPrefix x i)⁻¹‖}
  let C := crossoverCenterPhysicalChartComplement
    (fun z : Ω n × U[k,l n] ↦ Z n z.1) (fun z ↦ ginibreFrameQuadraticReadout z.2) (s n)
  have hSub : {z : Ω n × U[k,l n] | ε < |crossoverSourcePositiveFiniteCost (W n) (A n) z.2 -
      crossoverSourcePositiveContinuumCost A₀ (R z.2)|} ⊆ (univ ×ˢ E) ∪ (univ ×ˢ G) ∪ C := by
    intro z hz
    contrapose! hz
    have hKz : R z.2 ∈ K := by
      by_contra hh
      exact hz (Or.inl (Or.inl ⟨mem_univ _,hh⟩))
    have hG (i : Fin (l n+1)) : max ‖ginibreFrameAnchoredPrefix z.2 i‖
        ‖(ginibreFrameAnchoredPrefix z.2 i)⁻¹‖ ≤ B :=
      le_of_not_gt fun h ↦ hz (Or.inl (Or.inr ⟨mem_univ _,i,h⟩))
    have hs' (i : Fin (l n+1)) : ginibreFrameCoordinateSize (ginibreFrameClosedTangentField z.2 i) ≤ r :=
      (le_of_not_gt fun h ↦ hz (Or.inr (Or.inr ⟨i,Or.inr h⟩))).trans hSn
    have hAz : A n ∈ J := mem_insert_of_mem _ (mem_range_self n)
    have hF := hFn (show 0 < (W n : ℝ) by exact_mod_cast hW n) (A n) hAz z.2 hKz
      (fun i ↦ (le_max_left _ _).trans (hG i)) (fun i ↦ (le_max_right _ _).trans (hG i)) hs'
    have hd₁ : dist (A n,R z.2) (A₀,R z.2) < δ := by
      rw [Prod.dist_eq,dist_self,max_lt_iff]
      exact ⟨hN,hδ⟩
    have hU := hClose _ (show (A n,R z.2) ∈ J ×ˢ K from ⟨hAz,hKz⟩)
      _ (show (A₀,R z.2) ∈ J ×ˢ K from ⟨mem_insert _ _,hKz⟩) hd₁
    rw [Real.dist_eq] at hU
    change |crossoverSourcePositiveContinuumCost (A n) (R z.2) -
      crossoverSourcePositiveContinuumCost A₀ (R z.2)| < ε/2 at hU
    exact not_lt_of_ge ((abs_sub_le _ _ _).trans ((add_le_add hF hU.le).trans_eq (add_halves ε)))
  have hET : μ n (univ ×ˢ E) ≤ d/3 := by
    rw [Measure.prod_prod]
    exact ((mul_le_mul' hMn hKn).trans hBudget)
  have hGT : μ n (univ ×ˢ G) ≤ d/3 := by
    rw [Measure.prod_prod]
    exact ((mul_le_mul' hMn hBn).trans hBudget)
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans
    ((add_le_add ((measure_union_le _ _).trans (add_le_add hET hGT)) hCn).trans ?_))
  calc
    d/3+d/3+d/3 = 3*(d/3) := by rw [show (3:ℝ≥0∞)=1+1+1 by norm_num, add_mul,add_mul,one_mul]
    _ = d := by rw [mul_comm, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
    _ ≤ d := le_rfl

end NHBandPoisson
