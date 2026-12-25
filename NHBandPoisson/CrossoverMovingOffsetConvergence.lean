module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! Moving-offset convergence gives local uniformity. The extension
of a subsequence uses the limiting offset at the missing indices. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

theorem exists_tendsto_extension_along_strictMono {X : Type*} [PseudoMetricSpace X]
    {θ : ℕ→ℕ} (hθ : StrictMono θ) {v : ℕ→X} {x : X} (hv : Tendsto v atTop (𝓝 x)) :
    ∃ w : ℕ→X,Tendsto w atTop (𝓝 x) ∧ ∀ j,w (θ j)=v j := by
  classical
  let w := Function.extend θ v (fun _ ↦ x)
  have hw (j : ℕ) : w (θ j)=v j := hθ.injective.extend_apply _ _ _
  refine ⟨w,?_,hw⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨j,hj⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hv ε hε)
  filter_upwards [eventually_ge_atTop (θ j)] with n hn
  by_cases he : ∃ i,θ i=n
  · obtain ⟨i,rfl⟩ := he
    rw [hw]
    exact hj i (hθ.le_iff_le.mp hn)
  · rw [show w n=x from Function.extend_apply' _ _ _ he,dist_self]
    exact hε

theorem tendstoLocallyUniformly_of_movingOffset {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {F : ℕ→X→Y} {f : X→Y}
    (h : ∀ (x : X) (xN : ℕ→X), Tendsto xN atTop (𝓝 x) →
      Tendsto (fun n ↦ F n (xN n)) atTop (𝓝 (f x))) :
    TendstoLocallyUniformly F f atTop := by
  have hJoint (x : X) :
      Tendsto (fun v : ℕ×X ↦ F v.1 v.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x)) := by
    rw [tendsto_iff_seq_tendsto]
    intro v hv
    have hn : Tendsto (fun j ↦ (v j).1) atTop atTop := tendsto_fst.comp hv
    have hx : Tendsto (fun j ↦ (v j).2) atTop (𝓝 x) := tendsto_snd.comp hv
    by_contra hN
    rw [Metric.tendsto_nhds] at hN
    push Not at hN
    obtain ⟨ε,hε,hBad⟩ := hN
    obtain ⟨φ,hφ,hφbad⟩ := extraction_of_frequently_atTop hBad
    obtain ⟨ψ,hψ,hθ⟩ := strictMono_subseq_of_tendsto_atTop (hn.comp hφ.tendsto_atTop)
    let θ j := (v (φ (ψ j))).1
    let d j := (v (φ (ψ j))).2
    have hθ' : StrictMono θ := hθ
    have hd : Tendsto d atTop (𝓝 x) := hx.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
    obtain ⟨w,hw,hwθ⟩ := exists_tendsto_extension_along_strictMono hθ' hd
    have hLim := (h x w hw).comp hθ'.tendsto_atTop
    have hLim' : Tendsto (fun j ↦ F (θ j) (d j)) atTop (𝓝 (f x)) := by
      apply hLim.congr
      intro j
      exact congrArg (F (θ j)) (hwθ j)
    obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp hLim' ε hε).exists
    exact (not_lt_of_ge (hφbad (ψ j))) hj
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε x
  have hε' : 0<ε/3 := by positivity
  have hE := Metric.tendsto_nhds.mp (hJoint x) (ε/3) hε'
  obtain ⟨s,hs,U,hU,hNear⟩ := eventually_prod_iff.mp hE
  refine ⟨U,hU,hs.mono fun n hn y hy ↦ ?_⟩
  have hN : dist (F n y) (f x)<ε/3 := hNear hn hy
  have hY : dist (f y) (f x)≤ε/3 := by
    have hm : Tendsto (fun m ↦ F m y) atTop (𝓝 (f y)) := h y (fun _ ↦ y) tendsto_const_nhds
    have hc : Continuous (fun v : Y ↦ dist v (f x)) := continuous_dist.comp (continuous_id.prodMk continuous_const)
    apply le_of_tendsto (hc.continuousAt.tendsto.comp hm)
    exact hs.mono fun m hm ↦ (hNear hm hy).le
  rw [dist_comm (f y) (F n y)]
  exact (dist_triangle _ (f x) _ |>.trans
    (add_le_add hN.le (by rw [dist_comm]))).trans_lt (by linarith)

end NHBandPoisson
