module

public import ExpandedPartitionMatching
public import NHBandPoisson.CoupledDiskLaplace

/-! Uniformity of the direct comparison in the disk radius. The expected
error for a moving disk differs from that of a nearby fixed radius by
at most the two expected annular counts. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

private theorem physical_annulus_bound {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → I → ℂ} (hX : Measurable X)
    (u : ℂ) {r s η : ℝ}
    (hr : |(∫ p, configurationDiskCount (X p) u r ∂μ) - Real.pi*r^2| ≤ η)
    (hs : |(∫ p, configurationDiskCount (X p) u s ∂μ) - Real.pi*s^2| ≤ η)
    (harea : |Real.pi*r^2 - Real.pi*s^2| < η) :
    (∫ p, |configurationDiskCount (X p) u r - configurationDiskCount (X p) u s| ∂μ) ≤ 3*η := by
  let f (r : ℝ) (p : Ω) := configurationDiskCount (X p) u r
  have hi (t : ℝ) : Integrable (f t) μ := integrable_configurationDiskCount μ hX u t
  have hm (r s : ℝ) (h : r ≤ s) :
      (∫ p, |f r p - f s p| ∂μ) = (∫ p, f s p ∂μ) - ∫ p, f r p ∂μ := by
    rw [← integral_sub (hi s) (hi r)]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by
      dsimp only
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
        (show f r p ≤ f s p from configurationDiskCount_mono_radius (X p) u h))])
  change |(∫ p, f r p ∂μ) - Real.pi*r^2| ≤ η at hr
  change |(∫ p, f s p ∂μ) - Real.pi*s^2| ≤ η at hs
  change (∫ p, |f r p - f s p| ∂μ) ≤ _
  rcases le_total r s with h|h
  · rw [hm r s h]
    linarith [(abs_le.mp hr).1,(abs_le.mp hs).2,(abs_lt.mp harea).1]
  · simp_rw [abs_sub_comm (f r _) (f s _)]
    rw [hm s r h]
    linarith [(abs_le.mp hr).2,(abs_le.mp hs).1,(abs_lt.mp harea).2]

private theorem physical_integral_abs_sub {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {x y x' y' : Ω → ℝ}
    (hx : Integrable x μ) (hy : Integrable y μ) (hx' : Integrable x' μ) (hy' : Integrable y' μ) :
    (∫ p, |x p-y p| ∂μ) ≤ (∫ p, |x p-x' p| ∂μ) +
      ((∫ p, |x' p-y' p| ∂μ) + ∫ p, |y p-y' p| ∂μ) := by
  have hi : Integrable (fun p ↦ |x p-x' p|) μ := (hx.sub hx').abs
  have hj : Integrable (fun p ↦ |x' p-y' p|) μ := (hx'.sub hy').abs
  have hk : Integrable (fun p ↦ |y p-y' p|) μ := (hy.sub hy').abs
  have hl : Integrable (fun p ↦ |x' p-y' p| + |y p-y' p|) μ := hj.add hk
  rw [← integral_add hj hk, ← integral_add hi hl]
  apply integral_mono (hx.sub hy).abs (hi.add (hj.add hk))
  intro p
  exact (abs_sub_le (x p) (x' p) (y p)).trans
    (add_le_add_right ((abs_sub_le (x' p) (y' p) (y p)).trans_eq (by rw [abs_sub_comm (y' p)]; rfl)) _)

set_option maxHeartbeats 1000000 in
/-- The unfolded comparison holds uniformly over compact intervals of
positive radii, as well as bounded sets of disk centers. -/
theorem expanded_partition_disk_comparison_uniform {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    {W L : ℕ → ℕ} {z : ℕ → ℂ} (P : ∀ n, OpenPathPartition (L n))
    (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 1 ≤ L n) (hz : ∀ n, z n ∈ bulk δ)
    (hb : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop)
    (hP : ∀ᶠ n in atTop, ExpandedBalancedPartition (W n) (L n) (P n))
    {K a b ε : ℝ} (hK : 0 < K) (ha : 0 < a) (hb' : 0 < b) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u : ℂ, ‖u‖ ≤ K → ∀ r ∈ Icc a b,
      let t := poissonCutScale W L z n
      (∫ A : BandMatrix (W n) (L n), |configurationDiskCount
        (fun j ↦ (t:ℂ)*(orderedEigenvalues A j-z n)) u r -
        configurationDiskCount ((P n).unfoldedRingLeafEigenvalues t (z n) A) u r|
        ∂matrixLaw (W n) (L n)) ≤ ε := by
  classical
  let η := ε/7
  have hη : 0 < η := by unfold η; positivity
  let U (s : Icc a b) := {r : ℝ | |Real.pi*r^2 - Real.pi*(s:ℝ)^2| < η}
  have ho (s : Icc a b) : IsOpen (U s) := isOpen_lt (by fun_prop) continuous_const
  have hc : Icc a b ⊆ ⋃ s, U s := fun r hr ↦
    mem_iUnion.mpr ⟨⟨r,hr⟩, by simpa [U] using hη⟩
  obtain ⟨S,hS⟩ := isCompact_Icc.elim_finite_subcover U ho hc
  have hFixed (s : Icc a b) :=
    expanded_partition_disk_comparison hδ hδ' P hW hL hz hb hP K hK s (ha.trans_le s.property.1) η hη
  have hMean := expanded_partition_window_mean hδ hδ' P hW hL hz hb hP (add_pos hK hb').le hη
  filter_upwards [hMean,(eventually_all_finset S).mpr (fun s _ ↦ hFixed s)]
    with n hm hd u hu r hr
  obtain ⟨s,hs,hArea⟩ := mem_iUnion₂.mp (hS hr)
  let t := poissonCutScale W L z n
  let μ := matrixLaw (W n) (L n)
  let X (A : BandMatrix (W n) (L n)) := fun j ↦ (t:ℂ)*(orderedEigenvalues A j-z n)
  let Y (A : BandMatrix (W n) (L n)) := (P n).unfoldedRingLeafEigenvalues t (z n) A
  have hX : Measurable X := measurable_unfoldedRingEigenvalues _ _
  have hY : Measurable Y := (P n).measurable_unfoldedRingLeafEigenvalues _ _
  have hm' (v : ℝ) (hv : v ∈ Icc a b) :
      |(∫ A, configurationDiskCount (X A) u v ∂μ) - Real.pi*v^2| ≤ η ∧
      |(∫ A, configurationDiskCount (Y A) u v ∂μ) - Real.pi*v^2| ≤ η := by
    have h := hm (ball u v) measurableSet_ball (poisson_disk_subwindow hu hv.2)
    have hv' := (ha.trans_le hv.1).le
    have hvArea : volume.real (ball u v) = Real.pi*v^2 := by
      rw [measureReal_def,complexVolume_ball_eq_ofReal _ hv',ENNReal.toReal_ofReal (by positivity)]
    simp_rw [scaledBandWindowCount_cast_eq_sum,hvArea] at h
    exact h
  have hx := physical_annulus_bound μ hX u (hm' r hr).1 (hm' s s.property).1 hArea
  have hy := physical_annulus_bound μ hY u (hm' r hr).2 (hm' s s.property).2 hArea
  refine (physical_integral_abs_sub (integrable_configurationDiskCount μ hX u r)
    (integrable_configurationDiskCount μ hY u r) (integrable_configurationDiskCount μ hX u s)
    (integrable_configurationDiskCount μ hY u s)).trans ?_
  exact (add_le_add hx (add_le_add (hd s hs u hu) hy)).trans_eq (by unfold η; ring)

end NHBandPoisson
