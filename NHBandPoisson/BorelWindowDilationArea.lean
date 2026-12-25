module

public import NHBandPoisson.TranslatedBorelWindowCountLimit
public import NHBandPoisson.ComplexUnitDiskCoordinates

/-! Small dilations preserve bounded Borel observation windows in
area, including windows whose frontiers have positive area. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal symmDiff

namespace NHBandPoisson

theorem smul_preimage_subset_closedBall {c K : ℝ} {B : Set ℂ}
    (hc : 1/2≤c) (hBK : B⊆closedBall (0:ℂ) K) :
    (fun z : ℂ ↦ c • z) ⁻¹' B⊆closedBall (0:ℂ) (2*K) := by
  intro z hz
  have hz' := hBK hz
  rw [mem_closedBall,dist_zero_right] at hz' ⊢
  rw [norm_smul,Real.norm_of_nonneg (by linarith)] at hz'
  nlinarith only [hz',mul_nonneg (sub_nonneg.mpr hc) (norm_nonneg z)]

theorem volumeReal_smul_preimage {c : ℝ} (hc : 0<c) {B : Set ℂ} (hB : MeasurableSet B) :
    volume.real ((fun z : ℂ ↦ c • z) ⁻¹' B) = (c^2)⁻¹*volume.real B := by
  have hM : Measurable (fun z : ℂ ↦ c • z) := measurable_const_smul c
  have hEq := congrArg (fun μ : Measure ℂ ↦ μ B) (Measure.map_addHaar_smul (volume : Measure ℂ) hc.ne')
  rw [Measure.map_apply hM hB,Complex.finrank_real_complex,abs_of_nonneg (by positivity),Measure.smul_apply,
    smul_eq_mul] at hEq
  simp only [measureReal_def,hEq,ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg c))]

theorem tendsto_volumeReal_smul_preimage_symmDiff_of_nullFrontier
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 1)) {B : Set ℂ} {K : ℝ}
    (hK : 0<K) (hBK : B⊆closedBall (0:ℂ) K) (hNull : volume (frontier B)=0) :
    Tendsto (fun n ↦ volume.real (((fun z : ℂ ↦ c n • z) ⁻¹' B)∆B)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let r (j : ℕ) := (1/2:ℝ)^j
  have hr j : 0<r j := by unfold r; positivity
  have hr₀ : Tendsto r atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hBb : Bornology.IsBounded B := isBounded_closedBall.subset hBK
  have hThick := tendsto_volumeReal_frontier_thickening hBb hNull hr hr₀
  obtain ⟨j,hj⟩ := ((tendsto_order.mp hThick).2 ε hε).exists
  have hFin : (volume : Measure ℂ) (thickening (r j) (frontier B))≠∞ := by
    have hh := (hBb.closure.subset frontier_subset_closure).thickening (δ:=r j)
    exact measure_ne_top_of_subset subset_closure hh.isCompact_closure.measure_lt_top.ne
  filter_upwards [(tendsto_order.mp hc).1 (1/2) (by norm_num),
    (Metric.tendsto_nhds.mp hc) (r j/(2*K)) (by positivity)] with n hcn hNear
  rw [Real.dist_eq] at hNear
  have hSub : ((fun z : ℂ ↦ c n • z) ⁻¹' B)∆B⊆thickening (r j) (frontier B) := by
    intro z hz
    have hzK : ‖z‖≤2*K := by
      rcases mem_symmDiff.mp hz with h | h
      · simpa only [mem_closedBall,dist_zero_right] using
          smul_preimage_subset_closedBall hcn.le hBK h.1
      · have hZ : ‖z‖≤K := by simpa only [mem_closedBall,dist_zero_right] using hBK h.1
        linarith
    have hd : dist (c n • z) z<r j := by
      rw [dist_eq_norm,show c n • z-z=(c n-1) • z by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hzK (abs_nonneg _)).trans_lt
        ((lt_div_iff₀ (by positivity : 0<2*K)).mp hNear)
    by_contra hOut
    have hMem := mem_window_iff_in_ball_outside_frontier_thickening (hr j) hOut
      (c n • z) (mem_ball.mpr hd)
    rcases mem_symmDiff.mp hz with h | h
    · exact h.2 (hMem.mp h.1)
    · exact h.2 (hMem.mpr h.1)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono hSub hFin).trans_lt hj

set_option maxHeartbeats 1900000 in
theorem tendsto_volumeReal_smul_preimage_symmDiff
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 1)) {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    Tendsto (fun n ↦ volume.real (((fun z : ℂ ↦ c n • z) ⁻¹' B)∆B)) atTop (𝓝 0) := by
  obtain ⟨K,hK,hBK⟩ := hBb.subset_ball_lt 0 (0:ℂ)
  have hCK : B⊆closedBall (0:ℂ) K := hBK.trans ball_subset_closedBall
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε/16
  have hη : 0<η := by unfold η; positivity
  obtain ⟨D,hD,hNull,hDK,hErr⟩ := exists_compact_areaNullFrontier_symmDiff_closedBall_lt hB hCK
    (ENNReal.ofReal_ne_zero_iff.mpr hη)
  have hErr' : volume.real (B∆D)≤η := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hErr.le
    simpa only [measureReal_def,ENNReal.toReal_ofReal hη.le] using h
  have hSmall := tendsto_volumeReal_smul_preimage_symmDiff_of_nullFrontier hc hK hDK hNull
  filter_upwards [(tendsto_order.mp hc).1 (1/2) (by norm_num),(tendsto_order.mp hSmall).2 (ε/2) (by positivity)]
    with n hn hDN
  let F (z : ℂ) := c n • z
  let U := (F ⁻¹' B)∆(F ⁻¹' D)
  let V := (F ⁻¹' D)∆D
  let G := D∆B
  have hU : volume.real U≤4*η := by
    change volume.real ((F ⁻¹' B)∆(F ⁻¹' D))≤_
    rw [← preimage_symmDiff,volumeReal_smul_preimage (by linarith) (hB.symmDiff hD.measurableSet)]
    have hc₁ : 0<(c n)^2 := pow_pos (by linarith) _
    have hc₄ : ((c n)^2)⁻¹≤4 := by
      rw [← one_div,div_le_iff₀ hc₁]
      nlinarith only [hn,mul_nonneg (sub_nonneg.mpr hn.le) (by linarith : 0<c n+1/2).le]
    exact mul_le_mul hc₄ hErr' measureReal_nonneg (by norm_num)
  have hSub : (F ⁻¹' B)∆B⊆U∪(V∪G) :=
    (symmDiff_triangle (F ⁻¹' B) (F ⁻¹' D) B).trans (union_subset_union_right _ (symmDiff_triangle (F ⁻¹' D) D B))
  have hFin : (volume : Measure ℂ) (U∪(V∪G))≠∞ := by
    apply measure_ne_top_of_subset _ (isCompact_closedBall (0:ℂ) (2*K)).measure_lt_top.ne
    have hB' := smul_preimage_subset_closedBall hn.le hCK
    have hD' := smul_preimage_subset_closedBall hn.le hDK
    have hK' := closedBall_subset_closedBall (x:= (0:ℂ)) (show K≤2*K by linarith)
    exact union_subset (symmDiff_subset_union.trans (union_subset hB' hD'))
      (union_subset (symmDiff_subset_union.trans (union_subset hD' (hDK.trans hK')))
        (symmDiff_subset_union.trans (union_subset (hDK.trans hK') (hCK.trans hK'))))
  have hG : volume.real G≤η := by change volume.real (D∆B)≤η; rwa [symmDiff_comm]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  calc
    _≤volume.real (U∪(V∪G)) := measureReal_mono hSub hFin
    _≤volume.real U+(volume.real V+volume.real G) :=
      (measureReal_union_le U _).trans (add_le_add le_rfl (measureReal_union_le V G))
    _<ε := by
      dsimp only [η] at hU hG
      linarith only [hU,show volume.real V<ε/2 from hDN,hG,hε]

end NHBandPoisson
