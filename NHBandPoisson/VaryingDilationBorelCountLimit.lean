module

public import NHBandPoisson.DilatedPoissonBorelCounts
public import NHBandPoisson.NaturallyUnfoldedBorelCountVariation

/-! Joint Borel window count approximation is stable under convergent
positive dilation factors, including positive-area frontiers. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric Set
open scoped Topology ENNReal BigOperators symmDiff

namespace NHBandPoisson

set_option maxHeartbeats 2200000 in
theorem tendstoUniformly_dilatedBandWindowCounts
    {W L : ℕ → ℕ} (μ : ∀ n,Measure (BandMatrix (W n) (L n))) [∀ n,IsProbabilityMeasure (μ n)]
    (s : ℕ → ℝ) (z : ℕ → ℂ) {d : ℕ → Ioi (0:ℝ)} {a : Ioi (0:ℝ)}
    (hD : Tendsto d atTop (𝓝 a)) {m : ℕ} {B : Fin m → Set ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i))
    (hTV : ∀ U : Fin m → Set ℂ,(∀ i,MeasurableSet (U i)) → (∀ i,Bornology.IsBounded (U i)) →
      TendstoUniformly (fun n Q ↦ (scaledBandWindowCountVectorLaw (μ n) (s n) (z n) U).real Q)
        (fun Q ↦ (PlanarPoissonSample.borelWindowCountVectorLaw U).real Q) atTop)
    (hMean : ∀ R>0,∃ C≥0,∀ᶠ n in atTop,∀ T⊆closedBall (0:ℂ) R,MeasurableSet T →
      (∫ A,(scaledBandWindowCount (s n) (z n) T A:ℝ) ∂μ n)≤C*volume.real T) :
    TendstoUniformly (fun n Q ↦
      (scaledBandWindowCountVectorLaw (μ n) ((d n:ℝ)*s n) (z n) B).real Q)
      (fun Q ↦ ((dilatedPlanarLaw a unitPlanarPoissonLaw : Measure PlanarVagueMeasure).map
        (planarVagueWindowCountVector B)).real Q) atTop := by
  let U (i : Fin m) := (fun w : ℂ ↦ (a:ℝ) • w) ⁻¹' (B i)
  have hU i : MeasurableSet (U i) := measurable_const_smul _ (hB i)
  have hUb i : Bornology.IsBounded (U i) := isBounded_smul_preimage_of_pos a.property (hBb i)
  obtain ⟨K,hK,hKSub⟩ := (Bornology.isBounded_iUnion.mpr hUb).subset_ball_lt 0 (0:ℂ)
  have hUK i : U i⊆closedBall (0:ℂ) K :=
    (subset_iUnion _ i).trans (hKSub.trans ball_subset_closedBall)
  let r n := (d n:ℝ)/(a:ℝ)
  have hD' : Tendsto (fun n ↦ (d n:ℝ)) atTop (𝓝 (a:ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hD
  have hr : Tendsto r atTop (𝓝 1) := by
    simpa only [r,div_self a.property.ne'] using hD'.div_const (a:ℝ)
  let V (n : ℕ) (i : Fin m) := (fun w : ℂ ↦ r n • w) ⁻¹' (U i)
  have hV n i : MeasurableSet (V n i) := measurable_const_smul _ (hU i)
  let E n := ⋃ i,V n i∆U i
  have hE n : MeasurableSet (E n) := MeasurableSet.iUnion fun i ↦ (hV n i).symmDiff (hU i)
  have hBound : ∀ᶠ n in atTop,E n⊆closedBall (0:ℂ) (2*K) := by
    filter_upwards [(tendsto_order.mp hr).1 (1/2) (by norm_num)] with n hn
    apply iUnion_subset
    intro i
    exact symmDiff_subset_union.trans (union_subset (smul_preimage_subset_closedBall hn.le (hUK i))
      ((hUK i).trans (closedBall_subset_closedBall (by linarith))))
  obtain ⟨C,hC,hMean⟩ := hMean (2*K) (by positivity)
  have hVolume i : Tendsto (fun n ↦ volume.real (V n i∆U i)) atTop (𝓝 0) :=
    tendsto_volumeReal_smul_preimage_symmDiff hr (hU i) (hUb i)
  have hErr : Tendsto (fun n ↦ C*volume.real (E n)) atTop (𝓝 0) := by
    have hSum := tendsto_finsetSum Finset.univ (fun i _ ↦ hVolume i)
    simp only [Finset.sum_const_zero] at hSum
    have h := squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ measureReal_iUnion_fintype_le (fun i ↦ V n i∆U i)) hSum
    simpa only [mul_zero] using h.const_mul C
  have hLaw (n : ℕ) : scaledBandWindowCountVectorLaw (μ n) ((d n:ℝ)*s n) (z n) B=
      scaledBandWindowCountVectorLaw (μ n) (s n) (z n) (V n) := by
    unfold scaledBandWindowCountVectorLaw
    congr 1
    funext A i
    rw [scaledBandWindowCount_mul_scale]
    have he : (fun w : ℂ ↦ (d n:ℝ) • w) ⁻¹' (B i)=V n i := by
      ext w
      change ((d n:ℝ) • w∈B i) ↔ (a:ℝ) • (r n • w)∈B i
      rw [smul_smul,show (a:ℝ)*r n=(d n:ℝ) by unfold r; rw [mul_comm,div_mul_cancel₀ _ a.property.ne']]
    rw [he]
  rw [map_dilatedUnitPlanarPoissonLaw_planarVagueWindowCountVector a B hB]
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hBound,hMean,(tendsto_order.mp hErr).2 (ε/2) (by positivity),
    Metric.tendstoUniformly_iff.mp (hTV U hU hUb) (ε/2) (by positivity)] with n hn hm he hNear Q
  rw [dist_comm,Real.dist_eq,hLaw]
  let F := (scaledBandWindowCountVectorLaw (μ n) (s n) (z n) (V n)).real Q
  let G := (scaledBandWindowCountVectorLaw (μ n) (s n) (z n) U).real Q
  let T := (PlanarPoissonSample.borelWindowCountVectorLaw U).real Q
  change |F-T|<ε
  have hChange : |F-G|<ε/2 :=
    ((abs_scaledBandWindowCountVectorLaw_sub_le_mean (μ n) (s n) (z n) (hV n) hU (hE n)
      (fun i ↦ subset_iUnion (fun i ↦ V n i∆U i) i) Q).trans (hm (E n) hn (hE n))).trans_lt he
  have hModel : |G-T|<ε/2 := by
    have h := hNear Q
    rw [dist_comm,Real.dist_eq] at h
    exact h
  linarith only [abs_sub_le F G T,hChange,hModel]

end NHBandPoisson
