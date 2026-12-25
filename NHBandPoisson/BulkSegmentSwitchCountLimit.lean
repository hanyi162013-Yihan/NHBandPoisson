module

public import NHBandPoisson.BulkDyadicSwitchCountLaw
public import NHBandPoisson.FullSequenceLabelCoupling

/-! A common refining mesh yields the Poisson segment count in
total variation for both boundary conditions, with convergence of means. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

open PlanarPoissonSample

private theorem tendsto_integral_dyadicNearestSwitchCount (a b : ℂ) :
    Tendsto (fun k ↦ ∫ p, (dyadicNearestSwitchCount a b k p : ℝ) ∂law)
      atTop (𝓝 ((4/Real.pi)*dist a b)) := by
  have h := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp (tendsto_lintegral_dyadicNearestSwitchCount a b)
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  apply h.congr
  intro k
  have hMeas : Measurable (fun p ↦ (dyadicNearestSwitchCount a b k p : ℝ)) :=
    (Measurable.of_discrete : Measurable (fun n : ℕ ↦ (n : ℝ))).comp (measurable_dyadicNearestSwitchCount a b k)
  change (∫⁻ p, (dyadicNearestSwitchCount a b k p : ℝ≥0∞) ∂law).toReal = _
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity) hMeas.aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast]

private theorem tendstoUniformly_diagonalDyadicNearestSwitchCountLaw (a b : ℂ) :
    TendstoUniformly
      (fun k S ↦ (law.map (fun p ↦ (dyadicNearestSwitchCount a b k p,dyadicNearestSwitchCount a b k p))).real S)
      (fun S ↦ (law.map (fun p ↦ (segmentNearestSwitchInteger a b p,segmentNearestSwitchInteger a b p))).real S) atTop := by
  have hK := measurable_dyadicNearestSwitchCount a b
  have hJ := measurable_segmentNearestSwitchInteger a b
  exact tendstoUniformly_labelLaw_of_ae_eventually_eq law (fun _ ↦ law) law
    (fun _ ↦ MeasurePreserving.id law) (MeasurePreserving.id law)
    (fun k ↦ (hK k).prodMk (hK k)) (hJ.prodMk hJ)
    ((ae_eventually_eq_segmentNearestSwitchInteger a b).mono fun p hp ↦
      hp.mono fun _ h ↦ Prod.ext h h)

set_option maxHeartbeats 11000000 in
theorem exists_bandJointSegmentSwitchCountLimit
    (hCoupling : BulkMovingClusteredRingOpenRankCoincidenceCoupling.{0})
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) (a b : ℂ) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    let μ n := matrixLaw (W n) (L n)
    let G := segmentNearestSwitchInteger a b
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      TendstoUniformly (fun n S ↦ ((μ n).map (bandJointDyadicNearestSwitchCount (s n) (z n) a b (k n))).real S)
        (fun S ↦ (law.map (fun p ↦ (G p,G p))).real S) atTop ∧
      ∀ v : Bool, Tendsto
        (fun n ↦ ∫ A, (bandDyadicNearestSwitchCount (s n) (z n) a b (k n) v A : ℝ) ∂μ n)
        atTop (𝓝 ((4/Real.pi)*dist a b)) := by
  intro s μ G
  let e (k : ℕ) : ℝ := 1/((k : ℝ)+1)
  have he (k : ℕ) : 0 < e k := by unfold e; positivity
  have he₀ : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let U k n (S : Set (ℕ × ℕ)) :=
    ((μ n).map (bandJointDyadicNearestSwitchCount (s n) (z n) a b k)).real S
  let P k (S : Set (ℕ × ℕ)) :=
    (law.map (fun p ↦ (dyadicNearestSwitchCount a b k p,dyadicNearestSwitchCount a b k p))).real S
  let Q (S : Set (ℕ × ℕ)) := (law.map (fun p ↦ (G p,G p))).real S
  let I k n v := ∫ A, (bandDyadicNearestSwitchCount (s n) (z n) a b k v A : ℝ) ∂μ n
  let J k := ∫ p, (dyadicNearestSwitchCount a b k p : ℝ) ∂law
  let T k n : Prop :=
    (∀ S, dist (P k S) (U k n S) < e k) ∧ ∀ v : Bool, dist (J k) (I k n v) < e k
  have hT k : ∀ᶠ n in atTop, T k n := by
    have h := tendsto_bandJointDyadicNearestSwitchCountLaw hCoupling hδ hδ' W L hW hL hN hScale z hz a b k
    have hUniform : TendstoUniformly (U k) (P k) atTop := h.1
    have hMean : ∀ᶠ n in atTop, ∀ v : Bool, dist (J k) (I k n v) < e k := by
      apply eventually_all.mpr
      intro v
      have hv : Tendsto (fun n ↦ I k n v) atTop (𝓝 (J k)) := h.2 v
      exact (Metric.tendsto_nhds.mp hv (e k) (he k)).mono fun _ hn ↦ by simpa only [dist_comm] using hn
    exact (Metric.tendstoUniformly_iff.mp hUniform (e k) (he k)).and hMean
  obtain ⟨k,hk,hStage⟩ := exists_tendsto_diagonal hT
  have hErrors : Tendsto (fun n ↦ e (k n)) atTop (𝓝 0) := he₀.comp hk
  refine ⟨k,hk,?_,?_⟩
  · change TendstoUniformly (fun n ↦ U (k n) n) Q atTop
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have hP : TendstoUniformly P Q atTop := tendstoUniformly_diagonalDyadicNearestSwitchCountLaw a b
    filter_upwards [hStage, hk.eventually (Metric.tendstoUniformly_iff.mp hP (ε/2) (by positivity)),
      hErrors.eventually (gt_mem_nhds (by positivity : 0 < ε/2))] with n hn hNear hSmall S
    exact (dist_triangle _ (P (k n) S) _).trans_lt (by linarith only [hn.1 S,hNear S,hSmall])
  · intro v
    change Tendsto (fun n ↦ I (k n) n v) atTop (𝓝 ((4/Real.pi)*dist a b))
    have hJ : Tendsto J atTop (𝓝 ((4/Real.pi)*dist a b)) := tendsto_integral_dyadicNearestSwitchCount a b
    apply (hJ.comp hk).congr_dist
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
      (hStage.mono fun _ h ↦ (h.2 v).le) hErrors

end NHBandPoisson
