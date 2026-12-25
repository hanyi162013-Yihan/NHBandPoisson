module

public import NHBandPoisson.WindowImageBandConfiguration
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! The bulk Poisson limit remains valid after selecting a finite
family of bounded Borel windows and applying a Borel map in each. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal CompactlySupported BigOperators

namespace NHBandPoisson

open FinitePlanarPoisson PlanarVagueMeasure

universe u

set_option maxHeartbeats 1550000 in
theorem tendstoUniformlyOn_windowImageBandConfigurationLaw_laplace_of_counts_and_mean
    (M : ∀ W L : ℕ,Measure (BandMatrix W L)) [∀ W L,IsProbabilityMeasure (M W L)]
    {ν : ℕ→ℂ→ℝ} (hCounts : BulkPoissonBorelWindowCountVariationLimit M ν)
    (hMean : UnfoldedWindowMeanLimit M ν)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (W L : ℕ→ℕ)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    {I : Type u} [Fintype I] {B : I→Set ℂ} {T : I→ℂ→ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i)) (hT : ∀ i,Measurable (T i))
    (f : PlanarLaplaceTest) :
    TendstoUniformlyOn (fun n z ↦
      let s := Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) z)
      ∫ p,(laplace p f:ℝ) ∂windowImageBandConfigurationLaw (M (W n) (L n)) s z hB hT)
      (fun _ ↦ ∫ p,(laplace p f:ℝ) ∂unitWindowImageLaw hB hBb hT) atTop (bulk δ) := by
  obtain ⟨R,hR,hBR⟩ := (Bornology.isBounded_iUnion.mpr hBb).subset_ball_lt 0 (0:ℂ)
  let g := windowImageTest B T f.val
  have hF : Measurable (f.val:ℂ→ℝ) := f.val.continuous.measurable
  have hg : Measurable g := measurable_windowImageTest hB hT hF
  have hg₀ (z : ℂ) : 0≤g z := windowImageTest_nonneg B T f.property z
  have hOut (z : ℂ) (hz : z∉closedBall (0:ℂ) R) : g z=0 :=
    windowImageTest_eq_zero_of_notMem_union T f.val (fun h ↦ hz (ball_subset_closedBall (hBR h)))
  let A := ‖f.val.toBoundedContinuousFunction‖
  have hA : 0≤A := norm_nonneg _
  have hBound : BddAbove (g '' closedBall (0:ℂ) R) := by
    refine ⟨(Fintype.card I:ℝ)*A,?_⟩
    rintro y ⟨z,_,rfl⟩
    change (∑ i,(B i).indicator (fun w ↦ f.val (T i w)) z)≤_
    calc
      _≤∑ _i : I,A := by
        apply Finset.sum_le_sum
        intro i _
        by_cases h : z∈B i
        · rw [indicator_of_mem h]
          exact f.val.toBoundedContinuousFunction.apply_le_norm (T i z)
        · rw [indicator_of_notMem h]
          exact hA
      _=_ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simp_rw [integral_windowImageBandConfigurationLaw_laplace,integral_unitWindowImageLaw_laplace hB hBb hT]
  exact tendstoUniformlyOn_unfoldedBorelLaplace_of_counts_and_mean M hCounts hMean hδ hδ' W L hW hL
    hN hScale hg hg₀ hR.le hOut hBound

def BulkWindowImagePointProcessLimit
    (M : ∀ W L : ℕ,Measure (BandMatrix W L)) [∀ W L,IsProbabilityMeasure (M W L)] (ν : ℕ→ℂ→ℝ) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (I : Type u) [Fintype I],∀ (B : I→Set ℂ) (T : I→ℂ→ℂ),
      ∀ (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i))
        (hT : ∀ i,Measurable (T i)),∀ z : ℕ→ℂ,
        (∀ n,z n∈bulk δ) →
        Tendsto (fun n ↦
          let s := Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) (z n))
          windowImageBandConfigurationLaw (M (W n) (L n)) s (z n) hB hT)
          atTop (𝓝 (unitWindowImageLaw hB hBb hT))

theorem bulkWindowImagePointProcessLimit_of_counts_and_mean
    (M : ∀ W L : ℕ,Measure (BandMatrix W L)) [∀ W L,IsProbabilityMeasure (M W L)]
    {ν : ℕ→ℂ→ℝ} (hCounts : BulkPoissonBorelWindowCountVariationLimit M ν)
    (hMean : UnfoldedWindowMeanLimit M ν) :
    BulkWindowImagePointProcessLimit.{u} M ν := by
  intro δ hδ hδ' W L hW hL hN hScale I _ B T hB hBb hT z hz
  apply tendsto_of_laplace (unitWindowImageLaw_innerRegular hB hBb hT)
  intro f
  have h := tendstoUniformlyOn_windowImageBandConfigurationLaw_laplace_of_counts_and_mean
    M hCounts hMean hδ hδ' W L hW hL hN hScale hB hBb hT f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with n hn
  rw [dist_comm]
  exact hn (z n) (hz n)

theorem unitWindowImageLaw_eq_poissonLaw_of_disjoint {I : Type*} [Fintype I]
    {B : I→Set ℂ} {T : I→ℂ→ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i))
    (hT : ∀ i,Measurable (T i)) (hDis : Pairwise fun i j ↦ Disjoint (B i) (B j)) :
    let : ∀ i,IsFiniteMeasure ((volume:Measure ℂ).restrict (B i)) := fun i ↦
      isFiniteMeasure_restrict.mpr (boundedWindow_volume_lt_top (hBb i)).ne
    unitWindowImageLaw hB hBb hT=law (∑ i,((volume:Measure ℂ).restrict (B i)).map (T i)) := by
  intro h
  let U := ⋃ i,B i
  let : IsFiniteMeasure ((volume:Measure ℂ).restrict U) :=
    isFiniteMeasure_restrict.mpr (boundedWindow_volume_lt_top (Bornology.isBounded_iUnion.mpr hBb)).ne
  change windowImageLaw (volume.restrict U) hB hT=_
  rw [windowImageLaw_eq_poissonLaw_of_disjoint _ hB hT hDis]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.restrict_restrict (hB i),inter_eq_left.mpr (subset_iUnion B i)]

end NHBandPoisson
