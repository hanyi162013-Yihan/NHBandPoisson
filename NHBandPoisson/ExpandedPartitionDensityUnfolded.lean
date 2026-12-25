module

public import NHBandPoisson.ExpandedPartitionDensityCounts
public import NHBandPoisson.BorelWindowDilationArea

/-! The direct sum of paths and the original ring both have unit intensity
after unfolding by the actual limiting density at the center. No boundary
regularity of the observation window is needed. -/

@[expose] public noncomputable section

open Filter Metric MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

variable {δ R ε : ℝ}

private theorem expanded_partition_indicator_scale (U : Set ℂ) (s t : ℝ) (w : ℂ) :
    ((fun y : ℂ ↦ t • y) ⁻¹' U).indicator (1 : ℂ → ℝ) ((s:ℂ)*w) =
      U.indicator (1 : ℂ → ℝ) (((s*t:ℝ):ℂ)*w) := by
  have h : t • ((s:ℂ)*w) = ((s*t:ℝ):ℂ)*w := by
    rw [Complex.real_smul,Complex.ofReal_mul]
    ring
  have hm : (s:ℂ)*w ∈ (fun y : ℂ ↦ t • y) ⁻¹' U ↔ ((s*t:ℝ):ℂ)*w ∈ U :=
    iff_of_eq (congrArg (fun x ↦ x ∈ U) h)
  by_cases hy : ((s*t:ℝ):ℂ)*w ∈ U
  · rw [indicator_of_mem (hm.mpr hy),indicator_of_mem hy]
    rfl
  · rw [indicator_of_notMem (mt hm.mp hy),indicator_of_notMem hy]

theorem expanded_partition_density_counts_unfolded {W L m : ℕ → ℕ}
    (hδ : 0 < δ) (hδ' : δ < 1) (hR : 0 ≤ R) (hε : 0 < ε)
    (hw : ∀ᶠ i in atTop, 1 ≤ W i) (hm : Tendsto (fun i ↦ (m i:ℝ) / W i) atTop atTop) :
    ∀ᶠ i in atTop, ∀ P : OpenPathPartition (L i), P.minimumLength (m i) →
      ∀ v ∈ bulk δ, ∀ U : Set ℂ, MeasurableSet U → U ⊆ closedBall 0 R →
      let s := Real.sqrt (((W i*L i:ℕ):ℝ)*bulkMeanDensityLimit (W i) v)
      |(∫ X : BandMatrix (W i) (L i), (scaledBandWindowCount s v U X : ℝ)
          ∂matrixLaw (W i) (L i)) - volume.real U| ≤ ε * volume.real U ∧
      |(∫ X : BandMatrix (W i) (L i), ∑ j, U.indicator (1 : ℂ → ℝ)
          (P.unfoldedRingLeafEigenvalues s v X j) ∂matrixLaw (W i) (L i)) - volume.real U|
          ≤ ε * volume.real U := by
  obtain ⟨c,hc,hν⟩ := expandedBulkDensity_lower hδ hδ'
  have h := expanded_partition_density_counts_eventually (L:=L) hδ hδ'
    (div_nonneg hR (Real.sqrt_nonneg c)) (mul_pos hε hc) hw hm
  filter_upwards [hw,h] with i hW hi
  intro P hP v hv U hU hsub s
  let d := bulkMeanDensityLimit (W i) v
  let t := Real.sqrt d
  let b := Real.sqrt ((W i*L i:ℕ):ℝ)
  let V := (fun y : ℂ ↦ t • y) ⁻¹' U
  have hd : c ≤ d := hν _ hW v hv
  have h0 := hc.trans_le hd
  have ht : 0<t := Real.sqrt_pos.mpr h0
  have hV : MeasurableSet V := (measurable_const_smul t) hU
  have hs : b*t = s := (Real.sqrt_mul (Nat.cast_nonneg _) d).symm
  have hVsub : V ⊆ closedBall 0 (R/Real.sqrt c) := by
    intro y hy
    have h := hsub hy
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg ht.le] at h
    rw [mem_closedBall,dist_zero_right,le_div_iff₀ (Real.sqrt_pos.mpr hc),mul_comm]
    exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hd) (norm_nonneg _)).trans h
  have harea : d * volume.real V = volume.real U := by
    rw [show volume.real V = (t^2)⁻¹ * volume.real U from volumeReal_smul_preimage ht hU,
      show t^2 = d from Real.sq_sqrt h0.le,← mul_assoc,mul_inv_cancel₀ h0.ne',one_mul]
  have herr : ε*c * volume.real V ≤ ε * volume.real U := by
    rw [mul_assoc,← harea]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd measureReal_nonneg) hε.le
  have hx (X : BandMatrix (W i) (L i)) :
      (scaledBandWindowCount b v V X : ℝ) = (scaledBandWindowCount s v U X : ℝ) := by
    rw [scaledBandWindowCount_cast_eq_sum,scaledBandWindowCount_cast_eq_sum,← hs]
    exact Finset.sum_congr rfl fun _ _ ↦ expanded_partition_indicator_scale U b t _
  have hy (X : BandMatrix (W i) (L i)) :
      (∑ j, V.indicator (1:ℂ → ℝ) (P.unfoldedRingLeafEigenvalues b v X j)) =
        ∑ j, U.indicator (1:ℂ → ℝ) (P.unfoldedRingLeafEigenvalues s v X j) := by
    rw [← hs]
    exact Finset.sum_congr rfl fun _ _ ↦ expanded_partition_indicator_scale U b t _
  have h₁ := hi P hP v hv V hV hVsub
  change |(∫ X : BandMatrix (W i) (L i), (scaledBandWindowCount b v V X : ℝ)
      ∂matrixLaw (W i) (L i)) - d * volume.real V| ≤ ε*c * volume.real V ∧
    |(∫ X : BandMatrix (W i) (L i), ∑ j, V.indicator (1:ℂ → ℝ)
      (P.unfoldedRingLeafEigenvalues b v X j) ∂matrixLaw (W i) (L i)) - d * volume.real V|
      ≤ ε*c * volume.real V at h₁
  simp_rw [hx,hy,harea] at h₁
  exact ⟨h₁.1.trans herr,h₁.2.trans herr⟩

end NHBandPoisson
