module

public import ExpandedMovingLift
public import CrossoverPoissonCountEndpoint

/-! Characterization of all physical-scale limits of Theorem 1.3 via
the set of cluster points of the local density. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Metric Set Asymptotics
open scoped ENNReal Topology NNReal

namespace NHBandPoisson

variable {ι : Type*} {l : Filter ι} {N W : ι → ℕ} {δ : ℝ}

/-- The expected count in the unit disk determines a positive intensity. -/
theorem expanded_proportional_injective : Function.Injective proportionalPlanarPoissonLaw := by
  intro p q h
  let B (_ : Fin 1) := ball (0:ℂ) 1
  have hB : ∀ i, MeasurableSet (B i) := fun _ ↦ measurableSet_ball
  have hb : ∀ i, Bornology.IsBounded (B i) := fun _ ↦ isBounded_ball
  have he := crossoverCountFirstMoment_proportional p hB hb
  rw [h, crossoverCountFirstMoment_proportional q hB hb] at he
  have hv : volume.real (ball (0:ℂ) 1) = Real.pi := by
    simp [Measure.real, Complex.volume_ball]
  simp only [B, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, hv] at he
  have hp : 0 < (p:ℝ) := p.prop
  have hq : 0 < (q:ℝ) := q.prop
  apply Subtype.ext
  exact mul_left_cancel₀ Real.pi_pos.ne'
    ((ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp he.symm)

private theorem cluster_subfilter {X : Type*} [TopologicalSpace X] {f : ι → X} {x : X} :
    MapClusterPt x l f ↔ ∃ k ≤ l, k.NeBot ∧ Tendsto f k (𝓝 x) := by
  constructor
  · intro hx
    exact ⟨_,inf_le_right, neBot_inf_comap_iff_map'.mpr hx, tendsto_iff_comap.mpr inf_le_left⟩
  · rintro ⟨k, hk, hne, ht⟩
    exact (ht.mapClusterPt : ClusterPt x (map f k)).mono (map_mono hk)

/-- A physical-scale limit exists precisely when the density has a
limit. Every possible limiting law is automatically Poisson. -/
theorem expanded_physical_limit_iff [l.NeBot] (hδ : 0 < δ) (hδ' : δ < 1)
    (hN : Tendsto N l atTop) (hw : ∀ᶠ i in l, 1 ≤ W i ∧ W i ∣ N i)
    (h : (fun i ↦ (W i : ℝ)) =o[l] (fun i ↦ Real.sqrt (N i : ℝ)))
    {z : ι → ℂ} (hz : ∀ᶠ i in l, z i ∈ bulk δ)
    {μ : ProbabilityMeasure PlanarVagueMeasure} :
    Tendsto (fun i ↦ scaledBandSpectralPointProcessLaw
      (matrixLaw (W i) (N i / W i)) (Real.sqrt (N i:ℝ)) (z i)) l (𝓝 μ) ↔
      ∃ p : Ioi (0:ℝ), Tendsto (fun i ↦ bulkMeanDensityLimit (W i) (z i)) l (𝓝 (p:ℝ)) ∧
        μ = proportionalPlanarPoissonLaw p := by
  constructor
  · intro ht
    obtain ⟨c,hc,hl⟩ := expandedBulkDensity_lower hδ hδ'
    obtain ⟨C,_,hu⟩ := expandedBulkDensity_upper hδ hδ'
    let ρ i := bulkMeanDensityLimit (W i) (z i)
    have hρ : ∀ᶠ i in l, ρ i ∈ Icc c C := by
      filter_upwards [hw,hz] with i hi zi
      exact ⟨hl _ hi.1 _ zi,hu _ hi.1 _ zi⟩
    have he (x : ℝ) (hx : x ∈ Icc c C) (hm : MapClusterPt x l ρ) :
        μ = proportionalPlanarPoissonLaw ⟨x,hc.trans_le hx.1⟩ := by
      obtain ⟨k,hk,hne,hx'⟩ := cluster_subfilter.mp hm
      exact tendsto_nhds_unique (ht.mono_left hk) (expanded_moving_site_process hδ hδ'
        (hN.mono_left hk) (hw.filter_mono hk) (h.mono hk) (hz.filter_mono hk)
        ⟨x,hc.trans_le hx.1⟩ hx')
    obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_mapClusterPt_of_frequently hρ.frequently
    refine ⟨⟨x,hc.trans_le hx.1⟩, isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hρ ?_,
      he x hx hm⟩
    intro y hy hm'
    exact congrArg Subtype.val (expanded_proportional_injective
      ((he y hy hm').symm.trans (he x hx hm)))
  · rintro ⟨p,hp,rfl⟩
    exact expanded_moving_site_process hδ hδ' hN hw h hz p hp

/-- For oscillating densities the full set of subsequential laws is
the image of the density cluster set, also for nonsequential filters. -/
theorem expanded_physical_cluster_iff (hδ : 0 < δ) (hδ' : δ < 1)
    (hN : Tendsto N l atTop) (hw : ∀ᶠ i in l, 1 ≤ W i ∧ W i ∣ N i)
    (h : (fun i ↦ (W i : ℝ)) =o[l] (fun i ↦ Real.sqrt (N i : ℝ)))
    {z : ι → ℂ} (hz : ∀ᶠ i in l, z i ∈ bulk δ)
    {μ : ProbabilityMeasure PlanarVagueMeasure} :
    MapClusterPt μ l (fun i ↦ scaledBandSpectralPointProcessLaw
      (matrixLaw (W i) (N i / W i)) (Real.sqrt (N i:ℝ)) (z i)) ↔
      ∃ p : Ioi (0:ℝ), MapClusterPt (p:ℝ) l (fun i ↦ bulkMeanDensityLimit (W i) (z i)) ∧
        μ = proportionalPlanarPoissonLaw p := by
  constructor
  · intro hμ
    obtain ⟨k,hk,hne,ht⟩ := cluster_subfilter.mp hμ
    obtain ⟨p,hp,he⟩ := (expanded_physical_limit_iff hδ hδ' (hN.mono_left hk)
      (hw.filter_mono hk) (h.mono hk) (hz.filter_mono hk)).mp ht
    exact ⟨p,cluster_subfilter.mpr ⟨k,hk,hne,hp⟩,he⟩
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨k,hk,hne,ht⟩ := cluster_subfilter.mp hp
    exact cluster_subfilter.mpr ⟨k,hk,hne, expanded_moving_site_process hδ hδ'
      (hN.mono_left hk) (hw.filter_mono hk) (h.mono hk) (hz.filter_mono hk) p ht⟩

end NHBandPoisson
