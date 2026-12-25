module

public import ExpandedPartitionHits
public import NHBandPoisson.ExpandedPartitionResidue
public import NHBandPoisson.ExpandedPartitionDensityUnfolded
public import NHBandPoisson.PoissonNearRetention

/-! Section 7.3, Steps 5–7. The same shifted window test is used in
both regimes. The derivative threshold is proportional to W inside
(6.3) and constant outside it. All estimates are uniform in the
center of the test disk on bounded sets. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem expanded_partition_window_mean {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    {W L : ℕ → ℕ} {z : ℕ → ℂ} (P : ∀ n, OpenPathPartition (L n))
    (hW : ∀ n, 1 ≤ W n) (_hL : ∀ n, 1 ≤ L n) (hz : ∀ n, z n ∈ bulk δ)
    (hb : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop)
    (hP : ∀ᶠ n in atTop, ExpandedBalancedPartition (W n) (L n) (P n))
    {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ U : Set ℂ, MeasurableSet U → U ⊆ closedBall 0 R →
      let t := poissonCutScale W L z n
      |(∫ X : BandMatrix (W n) (L n), (scaledBandWindowCount t (z n) U X : ℝ)
          ∂matrixLaw (W n) (L n)) - volume.real U| ≤ ε ∧
      |(∫ X : BandMatrix (W n) (L n), ∑ j, U.indicator (1 : ℂ → ℝ)
          ((P n).unfoldedRingLeafEigenvalues t (z n) X j) ∂matrixLaw (W n) (L n)) -
        volume.real U| ≤ ε := by
  let V := volume.real (closedBall (0:ℂ) R)
  have hp : 0 < V + 1 := add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one
  have h := expanded_partition_density_counts_unfolded (L:=L) hδ hδ' hR (div_pos hε hp)
    (Eventually.of_forall hW) (tendsto_expandedPartitionBlocks_div hW hb)
  filter_upwards [h,hP] with n hn hp' U hU hsub
  have hvol : volume.real U ≤ V := measureReal_mono hsub (isCompact_closedBall (0:ℂ) R).measure_lt_top.ne
  have hle : ε/(V+1)*volume.real U ≤ ε :=
    (mul_le_mul_of_nonneg_left (hvol.trans (le_add_of_nonneg_right zero_le_one))
      (div_pos hε hp).le).trans_eq (div_mul_cancel₀ ε hp.ne')
  obtain ⟨hX,hY⟩ := hn (P n) hp'.min _ (hz n) U hU hsub
  exact ⟨hX.trans hle,hY.trans hle⟩

def expandedCutCore {L : ℕ → ℕ} (W : ℕ → ℕ) (P : ∀ n, OpenPathPartition (L n)) (n : ℕ)
    (j : (P n).Leaf) := expandedPartitionCore (W n) (L n) ((P n).leafLength j)

theorem expanded_partition_retained {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    {W L : ℕ → ℕ} {z : ℕ → ℂ} (P : ∀ n, OpenPathPartition (L n))
    (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 1 ≤ L n) (hz : ∀ n, z n ∈ bulk δ)
    (hb : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop)
    (hP : ∀ᶠ n in atTop, ExpandedBalancedPartition (W n) (L n) (P n))
    {K r ε ρ₀ : ℝ} (hK : 0 < K) (hr : 0 < r) (hε : 0 < ε) (hρ₀ : 0 < ρ₀) :
    ∃ c > 0, ∃ ρ > 0, ρ ≤ ρ₀ ∧ ∀ᶠ n in atTop, ∀ u : ℂ, ‖u‖ ≤ K →
      ∃ H : BandMatrix (W n) (L n) → ℝ≥0∞, (∫⁻ A,H A ∂matrixLaw (W n) (L n)) ≤ ENNReal.ofReal ε ∧
        ∀ᵐ A ∂matrixLaw (W n) (L n), ∃ S,
          (P n).PoissonRetained (expandedCutCore W P n) A (z n) u (poissonCutScale W L z n)
            (K+r) ρ (expandedPartitionThreshold (W n) (L n) c) r S ∧
          ENNReal.ofReal (configurationDiskCount
            ((P n).unfoldedRingLeafEigenvalues (poissonCutScale W L z n) (z n) A) u (r-ρ)) ≤
            (S.card:ℝ≥0∞)+H A := by
  let t := poissonCutScale W L z
  obtain ⟨a,ha,ht,htop,hSN⟩ := expanded_partition_cut_scale hδ hδ' W L z hW hL hz hb
  have hR : 0 < K+r := add_pos hK hr
  obtain ⟨c,hc,hBad⟩ := expanded_partition_bad_marks hδ hδ' W L z P hW hL hz hb hP
    (K+r) hR (ε/3) (by positivity)
  obtain ⟨η,hη,ρ,hρ,hρle,hρ₁,hArea,hBound⟩ := exists_poisson_pair_radius (R:=K+r) hε hρ₀
  have hMean := expanded_partition_window_mean hδ hδ' P hW hL hz hb hP
    (show 0 ≤ K+r+2 by positivity) (lt_min zero_lt_one hη)
  have hMult := (expanded_partition_disk_moments hδ hδ' ha P hz ht htop hSN hW hL hb hP
    (R:=K+r+1) (by positivity)).2
  refine ⟨c,hc,ρ,hρ,hρle,?_⟩
  filter_upwards [hMean,hBad,hMult.eventually (gt_mem_nhds (by positivity : 0<ε/3))]
    with n hmean hbad hmult u hu
  apply poisson_retained_of_losses (P n) (expandedCutCore W P n) hu hρ hε.le hbad
  · exact (lintegral_poissonMultipleLoss_le (W:=W n) (P n) (ht n) (z n) (K+r+1)).trans (ENNReal.ofReal_le_ofReal hmult.le)
  · let Y := ((P n).unfoldedRingLeafEigenvalues (t n) (z n) :
      BandMatrix (W n) (L n)→(P n).LeafEigenvalue (W n)→ℂ)
    have hY : Measurable Y := (P n).measurable_unfoldedRingLeafEigenvalues (t n) (z n)
    refine le_trans (poisson_close_pairs_small (μ:=matrixLaw (W n) (L n)) Sigma.fst hY
      (fun i j hij ↦ indepFun_unfoldedRingLeafEigenvalues (P n) (t n) (z n) hij)
      hR hρ hη hρ₁ hArea ?_) (ENNReal.ofReal_le_ofReal hBound)
    intro v b _ hv
    have hsub : ball v b⊆closedBall (0:ℂ) (K+r+2) := by
      intro w hw
      rw [mem_closedBall]
      rw [mem_ball] at hw
      exact (dist_triangle w v 0).trans (by rw [dist_zero_right]; linarith)
    exact (hmean (ball v b) measurableSet_ball hsub).2


/-- L¹ convergence of the mismatches in any fixed-radius disk, uniformly
over its centers in a bounded set. This uses the original periodic matrix
and the direct sum of its cut principal paths on the same probability space. -/
theorem expanded_partition_disk_comparison {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    {W L : ℕ → ℕ} {z : ℕ → ℂ} (P : ∀ n, OpenPathPartition (L n))
    (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 1 ≤ L n) (hz : ∀ n, z n ∈ bulk δ)
    (hb : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop)
    (hP : ∀ᶠ n in atTop, ExpandedBalancedPartition (W n) (L n) (P n)) :
    ∀ K > 0, ∀ r > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ u : ℂ, ‖u‖ ≤ K →
      let t := poissonCutScale W L z n
      (∫ A : BandMatrix (W n) (L n), |configurationDiskCount
        (fun j ↦ (t:ℂ)*(orderedEigenvalues A j-z n)) u r -
        configurationDiskCount ((P n).unfoldedRingLeafEigenvalues t (z n) A) u r|
        ∂matrixLaw (W n) (L n)) ≤ ε := by
  intro K hK r hr ε hε
  let t := poissonCutScale W L z
  obtain ⟨_,_,ht,_,_⟩ := expanded_partition_cut_scale hδ hδ' W L z hW hL hz hb
  let η := ε/10
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨ρ₀,hρ₀,hρ₁,hArea⟩ := poisson_inner_disk_area_loss hη hr
  obtain ⟨c,hc,ρ,hρ,hrho,hRet⟩ := expanded_partition_retained hδ hδ' P hW hL hz hb hP hK hr hη hρ₀
  have hMiss := expanded_partition_misses hδ hδ' P hW hL hz hb (K+r) hρ hc
  have hXY := expanded_partition_window_mean hδ hδ' P hW hL hz hb hP (add_pos hK hr).le hη
  filter_upwards [hXY,hRet,hMiss.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))]
    with n hnXY hnR hnM u hu
  obtain ⟨H,hH,hS⟩ := hnR u hu
  have hMatch := (P n).poisson_disk_L1_le_of_retained (expandedCutCore W P n)
    (z:=z n) (u:=u) (r:=r) (hW n) (ht n) hρ (hrho.trans hρ₁) (expandedPartitionThreshold_pos (hW n) (L n) hc) hη.le hη.le hH hnM.le hS
  let x (A : BandMatrix (W n) (L n)) := configurationDiskCount
    (fun i ↦ (t n:ℂ)*(orderedEigenvalues A i-z n)) u r
  let y (b : ℝ) (A : BandMatrix (W n) (L n)) := configurationDiskCount
    ((P n).unfoldedRingLeafEigenvalues (t n) (z n) A) u b
  let μ := matrixLaw (W n) (L n)
  have hx : (∫ A,x A ∂μ)-volume.real (ball u r)≤η := by
    have h := (hnXY _ measurableSet_ball (poisson_disk_subwindow hu le_rfl)).1
    simp_rw [scaledBandWindowCount_cast_eq_sum] at h
    exact (le_abs_self _).trans h
  have hy (b : ℝ) (hb' : b≤r) : |(∫ A,y b A ∂μ)-volume.real (ball u b)|≤η :=
    (hnXY (ball u b) measurableSet_ball (poisson_disk_subwindow hu hb')).2
  refine hMatch.trans ?_
  change (∫ A,x A ∂μ)+(∫ A,y r A ∂μ)-2*(∫ A,y (r-ρ) A ∂μ)+2*(η+η)≤ε
  have h₁ := (abs_le.mp (hy r le_rfl)).2
  have h₂ := (abs_le.mp (hy (r-ρ) (sub_le_self r hρ.le))).1
  linarith [hArea ρ hρ hrho u,show ε=10*η by unfold η; ring]

end NHBandPoisson

