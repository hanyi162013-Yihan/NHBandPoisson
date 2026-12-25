module

public import ExpandedBorelSite
public import ExpandedPoisson
public import ExpandedRegionReadout
public import ExpandedPartitionWindows
public import ExpandedPhysicalWindows

/-! Direct proof in the site indexing of Theorem 1.3. It uses a single
partition through Section 7.3. The count result holds for arbitrary
bounded Borel windows. For disjoint windows the law is the product of
the corresponding Poisson measures. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped ENNReal Topology NNReal

namespace NHBandPoisson

universe u

variable {ι : Type*} {l : Filter ι} {N W : ι → ℕ} {δ : ℝ}

theorem expanded_partition_process_site_limit (hδ : 0 < δ) (hδ' : δ < 1)
    (hN : Tendsto N l atTop) (hw : ∀ᶠ i in l, 1 ≤ W i ∧ W i ∣ N i)
    (h : (fun i ↦ (W i : ℝ)) =o[l] (fun i ↦ Real.sqrt (N i : ℝ)))
    {z : ι → ℂ} (hz : ∀ᶠ i in l, z i ∈ bulk δ) :
    Tendsto (fun i ↦ scaledBandSpectralPointProcessLaw (matrixLaw (W i) (N i/W i))
      (Real.sqrt ((N i:ℝ)*bulkMeanDensityLimit (W i) (z i))) (z i)) l (𝓝 unitPlanarPoissonLaw) ∧
    (Tendsto W l atTop → Tendsto (fun i ↦ scaledBandSpectralPointProcessLaw
      (matrixLaw (W i) (N i/W i)) (Real.sqrt (N i:ℝ)) (z i)) l (𝓝 piInversePlanarPoissonLaw)) := by
  constructor
  · apply tendsto_def.mpr
    intro U hU
    let P (w n : ℕ) (v : ℂ) := scaledBandSpectralPointProcessLaw (matrixLaw w (n/w))
      (Real.sqrt ((n:ℝ)*bulkMeanDensityLimit w v)) v ∈ U
    have H : ∀ᶠ i in l, ∀ v ∈ bulk δ, P (W i) (N i) v := by
      refine expanded_poisson_site_lift hN hw h (G:=False) False.elim ?_
      intro w m h₁ h₂ hr _ v hv
      have hh := ((expanded_partition_theorem1_3 hδ hδ' h₁ h₂ hr).2 v hv).1.1
      filter_upwards [hh.eventually hU] with n hn
      unfold P
      rw [Nat.mul_div_cancel_left _ (h₁ n)]
      exact hn
    exact Filter.mem_of_superset (H.and hz) (fun i hi ↦ hi.1 (z i) hi.2)
  · intro hg
    apply tendsto_def.mpr
    intro U hU
    let P (w n : ℕ) (v : ℂ) := scaledBandSpectralPointProcessLaw (matrixLaw w (n/w))
      (Real.sqrt (n:ℝ)) v ∈ U
    have H : ∀ᶠ i in l, ∀ v ∈ bulk δ, P (W i) (N i) v := by
      refine expanded_poisson_site_lift hN hw h (G:=True) (fun _ ↦ hg) ?_
      intro w m h₁ h₂ hr h₃ v hv
      have hh := ((expanded_partition_theorem1_3 hδ hδ' h₁ h₂ hr).2 v hv).1.2 (h₃ trivial)
      filter_upwards [hh.eventually hU] with n hn
      unfold P
      rw [Nat.mul_div_cancel_left _ (h₁ n)]
      exact hn
    exact Filter.mem_of_superset (H.and hz) (fun i hi ↦ hi.1 (z i) hi.2)

theorem expanded_disjoint_counts_site_sup (hδ : 0 < δ) (hδ' : δ < 1)
    (hN : Tendsto N l atTop) (hw : ∀ᶠ i in l, 1 ≤ W i ∧ W i ∣ N i)
    (h : (fun i ↦ (W i : ℝ)) =o[l] (fun i ↦ Real.sqrt (N i : ℝ)))
    {I : Type} [Fintype I] {B : I → Set ℂ}
    (hB : ∀ i, MeasurableSet (B i)) (hb : ∀ i, Bornology.IsBounded (B i))
    (hDis : ∀ i j, i ≠ j → volume (B i ∩ B j) = 0) :
    Tendsto (fun i ↦ poissonSiteCountError δ (N i) (W i) B
      (fun z ↦ Real.sqrt ((N i:ℝ)*bulkMeanDensityLimit (W i) z)) 1) l (𝓝 0) ∧
    (Tendsto W l atTop → Tendsto (fun i ↦ poissonSiteCountError δ (N i) (W i) B
      (fun _ ↦ Real.sqrt (N i:ℝ)) Real.pi⁻¹) l (𝓝 0)) := by
  have he (p : ℝ) (hp : 0 < p) (n w : ℕ) (r : ℂ → ℝ) :
      expandedBorelCountError δ n w B r p = poissonSiteCountError δ n w B r p := by
    have hprod := (expandedPoissonRegionLaw_eq_readout ⟨p,hp⟩ hB hb).trans
      (proportionalPoisson_countLaw_product ⟨p,hp⟩ hB hb hDis)
    dsimp only at hprod
    unfold expandedBorelCountError poissonSiteCountError
    rw [hprod]
  have hh := expanded_borel_counts_site_sup hδ hδ' hN hw h hB hb
  simp_rw [he 1 zero_lt_one, he Real.pi⁻¹ (inv_pos.mpr Real.pi_pos)] at hh
  exact hh

/-- The same site-indexed statement as `expanded_poisson_theorem`,
via Section 7.3, also for sequences with oscillating widths. -/
theorem expanded_partition_poisson_theorem : ExpandedPoissonTheorem.{u} bulkMeanDensityLimit where
  finite _ hw := ⟨_,isContinuousRingDensityFamily_finiteRingDensity hw⟩
  limit _ hw _ hf _ hd hd' := ⟨hf.tendstoUniformlyOn hw hd hd',
    continuousOn_bulkMeanDensityLimit hw hd hd'⟩
  positive _ := expandedBulkDensity_lower
  rate := expandedBulkDensityRate
  uniform _ := expandedBulkDensity_tendstoUniformlyOn
  laplace := by
    intro ι l N W δ hd hd' hn hw h f hf hc hp
    apply (expanded_borel_laplace_site_sup hd hd' hn hw h hf.measurable
      (hc.isBounded.subset subset_closure) hp).congr'
    filter_upwards [hw] with i hi
    simp only [ringSpectralLaplace,unitPlanarPoissonLaplace,Nat.mul_div_cancel' hi.2]
  processes hd hd' hn hw h _ := expanded_partition_process_site_limit hd hd' hn hw h
  counts := by
    intro ι l N W δ hd hd' hn hw h I _ B hB hb _
    exact expanded_disjoint_counts_site_sup hd hd' hn hw h hB hb

end NHBandPoisson

