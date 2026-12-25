module

public import NHBandPoisson.PhysicalBarycenterPoissonSample
public import NHBandPoisson.PoissonIIDWindowMean

/-! A small perturbation of a location preserves membership in a
window unless the original location lies close to the boundary. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal

namespace NHBandPoisson

theorem mem_iff_of_dist_lt_of_notMem_frontierStrip {T : Set ℝ} {x y r : ℝ}
    (hDist : dist x y<r) (hx : x∉thickening r (frontier T)) :
    x∈T ↔ y∈T := by
  have hClean : ∀ z∈uIcc x y,z∉frontier T := by
    intro z hz hT
    exact hx (mem_thickening_iff.mpr ⟨z,hT,(Real.dist_left_le_of_mem_uIcc hz).trans_lt hDist⟩)
  have hCover : uIcc x y⊆interior T∪interior Tᶜ := by
    intro z hz
    by_cases h : z∈T
    · exact Or.inl (by by_contra h'; exact hClean z hz ⟨subset_closure h,h'⟩)
    · apply Or.inr
      rw [interior_compl]
      exact fun h' ↦ hClean z hz ⟨h',fun hin ↦ h (interior_subset hin)⟩
  have hDis : Disjoint (interior T) (interior Tᶜ) :=
    disjoint_left.mpr (fun _ h₁ h₂ ↦ (interior_subset h₂) (interior_subset h₁))
  rcases isPreconnected_uIcc.subset_or_subset isOpen_interior isOpen_interior hDis hCover with h | h
  · exact ⟨fun _ ↦ interior_subset (h right_mem_uIcc),fun _ ↦ interior_subset (h left_mem_uIcc)⟩
  · exact ⟨fun H ↦ False.elim ((interior_subset (h left_mem_uIcc)) H),
      fun H ↦ False.elim ((interior_subset (h right_mem_uIcc)) H)⟩

theorem exists_blockLocationBoundaryStrip {T : Set ℝ} (hT : uniformBlockLocationLaw (frontier T)=0)
    {η : ℝ} (hη : 0<η) :
    ∃ r>0,uniformBlockLocationLaw.real (thickening r (frontier T))<η ∧
      uniformBlockLocationLaw (frontier (thickening r (frontier T)))=0 := by
  obtain ⟨r,hLim,hR⟩ := exists_null_frontiers_thickening uniformBlockLocationLaw (frontier T)
  have hIn : Tendsto r atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within r hLim (.of_forall (fun n ↦ (hR n).1))
  have hTend := (tendsto_measure_thickening_of_isClosed (μ:=uniformBlockLocationLaw) (s:=frontier T)
    ⟨1,zero_lt_one,measure_ne_top _ _⟩ isClosed_frontier).comp hIn
  rw [hT] at hTend
  have hReal : Tendsto (fun n ↦ uniformBlockLocationLaw.real (thickening (r n) (frontier T))) atTop (𝓝 0) := by
    have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hTend
    change Tendsto (fun n ↦ (uniformBlockLocationLaw (thickening (r n) (frontier T))).toReal)
      atTop (𝓝 ((0:ℝ≥0∞).toReal)) at h
    simpa only [measureReal_def,ENNReal.toReal_zero] using h
  obtain ⟨n,hn⟩ := ((tendsto_order.mp hReal).2 η hη).exists
  exact ⟨r n,(hR n).1,hn,(hR n).2⟩

theorem boundedWindowBarycenterPoissonSampleLaw_real_locationHits_le {B : Set ℂ}
    (hBb : Bornology.IsBounded B) {T : Set ℝ} (hT : MeasurableSet T) :
    (boundedWindowBarycenterPoissonSampleLaw B hBb:Measure (PoissonIIDSample (ℂ×ℝ))).real
      (poissonIIDHits (Prod.snd ⁻¹' T))≤volume.real B*uniformBlockLocationLaw.real T := by
  let σ := (volume : Measure ℂ).restrict B
  let : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr (FinitePlanarPoisson.boundedWindow_volume_lt_top hBb).ne
  let π := FinitePlanarPoisson.positions σ
  let τ := uniformBlockLocationLaw
  let r := FinitePlanarPoisson.rate σ
  have hD : (Prod.snd ⁻¹' T : Set (ℂ×ℝ))=(univ:Set ℂ)×ˢT := by
    ext p
    simp
  have h := poissonIIDLaw_hits_le r (π.prod τ) (measurable_snd hT)
  rw [hD,Measure.prod_prod,measure_univ,one_mul] at h
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (measure_ne_top τ T)) h
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal] at he
  change _≤(r:ℝ)*τ.real T at he
  have hr : (r:ℝ)=volume.real B := by
    change (σ univ).toReal=volume.real B
    rw [Measure.restrict_apply_univ]
    rfl
  rw [hr] at he
  rw [hD]
  exact he

end NHBandPoisson
