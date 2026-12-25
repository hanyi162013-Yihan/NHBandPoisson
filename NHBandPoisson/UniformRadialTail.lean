module

public import NHBandPoisson.PoissonRadialCountLimit

/-! Continuous radial tails upgrade convergence at each radius to
uniform convergence over all radii and all bulk centers. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 800000 in
theorem tendstoUniformlyOn_radialTail_of_pointwise {X : Type*} {K : Set X} (hK : K.Nonempty)
    {A : ℕ→X→ℝ→ℝ} {q : ℝ→ℝ} (hq : Continuous q) (hq₀ : ∀ r,0≤q r)
    (hTail : Tendsto q atTop (𝓝 0))
    (hA : ∀ n,∀ x∈K,Antitone (A n x)) (hA₀ : ∀ n,∀ x∈K,∀ r,0≤A n x r)
    (h : ∀ r,TendstoUniformlyOn (fun n x ↦ A n x r) (fun _ ↦ q r) atTop K) :
    TendstoUniformlyOn (fun n (p : X×ℝ) ↦ A n p.1 p.2) (fun p ↦ q p.2) atTop
      (K×ˢIci 0) := by
  classical
  obtain ⟨x₀,hx₀⟩ := hK
  have hqAnti : Antitone q := fun r t hrt ↦
    le_of_tendsto_of_tendsto' ((h t).tendsto_at hx₀) ((h r).tendsto_at hx₀) (fun n ↦ hA n x₀ hx₀ hrt)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp ((tendsto_order.mp hTail).2 (ε/4) (by positivity))
  let R := max 1 R₀
  have hR : q R<ε/4 := hR₀ R (le_max_right _ _)
  let D := Icc (0:ℝ) R
  have hD : IsCompact D := isCompact_Icc
  have hLocal (v : D) : ∃ r>0,q ((v:ℝ)-r)-q ((v:ℝ)+r)<ε/4 := by
    obtain ⟨η,hη,hApprox⟩ := Metric.continuousAt_iff.mp (hq.continuousAt (x:=(v:ℝ)))
      (ε/8) (by positivity)
    have he (x : ℝ) (hx : dist x (v:ℝ)<η) : |q x-q (v:ℝ)|<ε/8 := by
      rw [← Real.dist_eq]
      exact hApprox hx
    have ha : dist ((v:ℝ)-η/2) (v:ℝ)<η := by
      rw [Real.dist_eq]
      apply abs_lt.mpr
      constructor <;> linarith
    have hb : dist ((v:ℝ)+η/2) (v:ℝ)<η := by
      rw [Real.dist_eq]
      apply abs_lt.mpr
      constructor <;> linarith
    refine ⟨η/2,by positivity,?_⟩
    linarith [(abs_lt.mp (he _ ha)).2,(abs_lt.mp (he _ hb)).1]
  choose r hr hSmall using hLocal
  obtain ⟨s,hs⟩ := hD.elim_finite_subcover (fun v : D ↦ ball (v:ℝ) (r v))
    (fun _ ↦ isOpen_ball) (fun v hv ↦ mem_iUnion.mpr ⟨⟨v,hv⟩,mem_ball_self (hr ⟨v,hv⟩)⟩)
  have hNear : ∀ᶠ n in atTop,∀ v∈s,∀ x∈K,
      |q ((v:ℝ)-r v)-A n x ((v:ℝ)-r v)|<ε/4 ∧
      |q ((v:ℝ)+r v)-A n x ((v:ℝ)+r v)|<ε/4 := by
    refine s.eventually_all.mpr (fun v _ ↦ ?_)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h ((v:ℝ)-r v)) (ε/4) (by positivity),
      Metric.tendstoUniformlyOn_iff.mp (h ((v:ℝ)+r v)) (ε/4) (by positivity)] with n hn hm x hx
    exact ⟨by simpa only [Real.dist_eq] using hn x hx,by simpa only [Real.dist_eq] using hm x hx⟩
  filter_upwards [hNear,Metric.tendstoUniformlyOn_iff.mp (h R) (ε/4) (by positivity)] with n hn hTailNear p hp
  let x := p.1
  let u := p.2
  have hx : x∈K := hp.1
  have hu₀ : 0≤u := hp.2
  change dist (q u) (A n x u)<ε
  rw [Real.dist_eq,abs_lt]
  by_cases hu : u≤R
  · obtain ⟨v,hv⟩ := mem_iUnion.mp (hs (show u∈D from ⟨hu₀,hu⟩))
    obtain ⟨hvs,huv⟩ := mem_iUnion.mp hv
    have hdist : |u-(v:ℝ)|<r v := by simpa only [mem_ball,Real.dist_eq] using huv
    have hl : (v:ℝ)-r v≤u := by linarith [(abs_lt.mp hdist).1]
    have hh : u≤(v:ℝ)+r v := by linarith [(abs_lt.mp hdist).2]
    have hAlo := hA n x hx hl
    have hAhi := hA n x hx hh
    have hqlo := hqAnti hl
    have hqhi := hqAnti hh
    have hEnd₁ := abs_lt.mp (hn v hvs x hx).1
    have hEnd₂ := abs_lt.mp (hn v hvs x hx).2
    exact ⟨by linarith [hSmall v,hEnd₁.1],by linarith [hSmall v,hEnd₂.2]⟩
  · have hRle : R≤u := le_of_lt (lt_of_not_ge hu)
    have hAlo := hA n x hx hRle
    have hqlo := hqAnti hRle
    have hEnd := abs_lt.mp (show |q R-A n x R|<ε/4 by simpa only [Real.dist_eq] using hTailNear x hx)
    exact ⟨by linarith [hq₀ u,hEnd.1],by linarith [hA₀ n x hx u]⟩

theorem scaledBandWindowCount_mono {W L : ℕ} (s : ℝ) (z : ℂ) (A : BandMatrix W L)
    {B D : Set ℂ} (h : B⊆D) :
    scaledBandWindowCount s z B A≤scaledBandWindowCount s z D A := by
  classical
  unfold scaledBandWindowCount finitePointWindowCount
  apply Finset.card_le_card
  intro j hj
  rw [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1,h hj.2⟩

theorem radialCountBelowProbability_antitone {W L : ℕ} (μ : Measure (BandMatrix W L))
    [IsFiniteMeasure μ] (s : ℝ) (z : ℂ) (k : ℕ) :
    Antitone (radialCountBelowProbability μ s z k) := by
  intro r R h
  refine measureReal_mono ?_ (measure_ne_top μ _)
  intro A hA
  exact (scaledBandWindowCount_mono s z A (ball_subset_ball h)).trans_lt hA

theorem radialCountBelowProbability_tendstoUniformlyOn_all_radii
    (M : ∀ W L : ℕ,Measure (BandMatrix W L)) [∀ W L,IsFiniteMeasure (M W L)]
    {ν : ℕ→ℂ→ℝ} (h : BulkPoissonBorelWindowCountVariationLimit M ν)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (W L : ℕ→ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ (W n:ℝ)*Real.log (((W n*L n:ℕ):ℝ))^(3/2:ℝ)/
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0)) (k : ℕ) :
    TendstoUniformlyOn (fun n (p : ℂ×ℝ) ↦ radialCountBelowProbability (M (W n) (L n))
      (Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) p.1)) p.1 k p.2) (fun p ↦ poissonRadialTail k p.2)
      atTop (bulk δ×ˢIci 0) := by
  have hK : (bulk δ).Nonempty := ⟨0,by
    change ‖(0:ℂ)‖^2≤1-δ
    simpa using sub_nonneg.mpr hδ'.le⟩
  refine tendstoUniformlyOn_radialTail_of_pointwise
    (A:=fun n z ↦ radialCountBelowProbability (M (W n) (L n))
      (Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) z)) z k)
    hK (continuous_poissonRadialTail k) (poissonRadialTail_nonneg k) (tendsto_poissonRadialTail_atTop_zero k)
    (fun n z _ ↦ radialCountBelowProbability_antitone _ _ _ _) (fun _ _ _ _ ↦ measureReal_nonneg) ?_
  exact radialCountBelowProbability_tendstoUniformlyOn M h hδ hδ' W L hW hL hN hScale k

/-- The kth radial tail converges uniformly over the bulk centers and
all nonnegative radii. -/
def BulkPoissonRadialCountLimit (M : ∀ W L : ℕ,Measure (BandMatrix W L)) (ν : ℕ→ℂ→ℝ) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) →
    Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ (W n:ℝ)*Real.log (((W n*L n:ℕ):ℝ))^(3/2:ℝ)/
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0) →
    ∀ k : ℕ,
      TendstoUniformlyOn (fun n (p : ℂ×ℝ) ↦ radialCountBelowProbability (M (W n) (L n))
        (Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) p.1)) p.1 k p.2) (fun p ↦ poissonRadialTail k p.2)
        atTop (bulk δ×ˢIci 0)

theorem bulkPoissonRadialCountLimit_of_borelWindowCountVariation
    (M : ∀ W L : ℕ,Measure (BandMatrix W L)) [∀ W L,IsFiniteMeasure (M W L)]
    {ν : ℕ→ℂ→ℝ} (h : BulkPoissonBorelWindowCountVariationLimit M ν) :
    BulkPoissonRadialCountLimit M ν :=
  fun _ hδ hδ' ↦ radialCountBelowProbability_tendstoUniformlyOn_all_radii M h hδ hδ'

theorem radialCountBelowProbability_one_eq_nearestTail {W L : ℕ} (μ : Measure (BandMatrix W L))
    (s : ℝ) (z : ℂ) (r : ℝ) :
    radialCountBelowProbability μ s z 1 r=
      μ.real {A | ∀ j,r≤‖(s:ℂ)*(orderedEigenvalues A j-z)‖} := by
  classical
  unfold radialCountBelowProbability
  congr 1
  ext A
  change scaledBandWindowCount s z (ball 0 r) A<1 ↔ _
  simp only [Nat.lt_one_iff,scaledBandWindowCount,finitePointWindowCount,Finset.card_eq_zero,
    Finset.filter_eq_empty_iff,Finset.mem_univ,true_implies,mem_ball,dist_zero_right,not_lt,mem_ofPred_eq]

theorem poissonRadialTail_one {r : ℝ} (hr : 0≤r) :
    poissonRadialTail 1 r=Real.exp (-Real.pi*r^2) := by
  simp [poissonRadialTail,max_eq_left hr,neg_mul]

end NHBandPoisson
