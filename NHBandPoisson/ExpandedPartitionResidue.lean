module

public import NHBandPoisson.ExpandedPartitionColumn
public import NHBandPoisson.PoissonResidueLimit
public import NHBandPoisson.PoissonNearCut
public import NHBandPoisson.ExpandedPartitionMarks

/-! Section 7.3, Step 6. Bound the number of missed retained poles by
the first moment of a column sum. The normalizing threshold changes
with the regime, while the coupling and the disk are unchanged. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

open scoped Topology


theorem expanded_cut_scale_bounds {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    {W L : ℕ → ℕ} {z : ℕ → ℂ} (hw : ∀ n, 1 ≤ W n) (hl : ∀ n, 1 ≤ L n)
    (hz : ∀ n,z n ∈ bulk δ)
    (ha : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop) :
    let t := poissonCutScale W L z
    ∃ c > 0, (∀ n, 0 < t n) ∧ Tendsto t atTop atTop ∧
      (∀ n,c*((W n*L n:ℕ):ℝ) ≤ t n ^ 2) ∧
      ∀ n, Real.sqrt c * Real.sqrt ((W n*L n:ℕ):ℝ) ≤ t n := by
  intro t
  obtain ⟨a,hapos,hpos,ht,hN⟩ := expanded_partition_cut_scale hδ hδ' W L z hw hl hz ha
  refine ⟨a,hapos,hpos,ht,hN,?_⟩
  intro n
  rw [← Real.sqrt_mul hapos.le]
  exact (Real.sqrt_le_left (hpos n).le).mpr (hN n)

private theorem expanded_partition_normalization {W L : ℕ} (hw : 1 ≤ W) (hl : 1 ≤ L)
    {t ρ c a E V : ℝ} (hρ : 0<ρ) (hc : 0<c) (ha : 0<a)
    (ht : a*Real.sqrt ((W*L:ℕ):ℝ) ≤ t) (hE : 0≤E) (hV : 0≤V) :
    (Real.pi*ρ*t*Real.sqrt 3*(expandedPartitionThreshold W L c)^2*W)⁻¹*
        (((W*L:ℕ):ℝ)*(E*V)) ≤
      expandedPartitionFactor W L*E*(V/(Real.pi*ρ*a*Real.sqrt 3*c^2)) := by
  refine (poisson_miss_normalization_le hw hl hρ (expandedPartitionThreshold_pos hw L hc)
    ha ht hE hV).trans_eq ?_
  have he : expandedPartitionThreshold W L c = c * expandedPartitionThreshold W L 1 := by
    unfold expandedPartitionThreshold
    split <;> ring
  rw [he,expandedPartitionFactor,poissonAspectRoot]
  have hp := expandedPartitionThreshold_pos hw L zero_lt_one
  field_simp

theorem expanded_partition_misses {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    {W L : ℕ → ℕ} {z : ℕ → ℂ} (P : ∀ n, OpenPathPartition (L n))
    (hw : ∀ n, 1 ≤ W n) (hl : ∀ n, 1 ≤ L n) (hz : ∀ n, z n ∈ bulk δ)
    (hb : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop)
    (R : ℝ) {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c) :
    Tendsto (fun n ↦ ∫⁻ X,(P n).poissonMissBound
      (fun j ↦ expandedPartitionCore (W n) (L n) ((P n).leafLength j))
      (z n) (poissonCutScale W L z n) R ρ (expandedPartitionThreshold (W n) (L n) c) X
      ∂matrixLaw (W n) (L n)) atTop (𝓝 0) := by
  let t := poissonCutScale W L z
  let V := volume.real (ball (0:ℂ) (R+1))
  have hv : 0 ≤ V := measureReal_nonneg
  obtain ⟨a,ha,_,ht,_,hlo⟩ := expanded_cut_scale_bounds hδ hδ' hw hl hz hb
  obtain ⟨d,hd,C,hC,H⟩ := expanded_partition_columns (half_pos hδ) (by linarith)
  have h := (tendsto_expandedPartition_error hw hl hb 40 hC.le hd).mul_const
    (V/(Real.pi*ρ*Real.sqrt a*Real.sqrt 3*c^2))
  rw [zero_mul] at h
  have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  rw [ENNReal.ofReal_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [(tendsto_expandedPartitionScale hw hb).eventually_ge_atTop 2,
    expanded_partition_shift hδ hδ' ht (R+1)] with n hn hu
  have hE := expandedPartitionError_nonneg (W n) (L n) 40 hC.le d
  refine ((P n).lintegral_poissonMissBound_le _ _ _ _ _ _ hE ?_).trans
    (ENNReal.ofReal_le_ofReal (expanded_partition_normalization (hw n) (hl n) hρ hc
      (Real.sqrt_pos_of_pos ha) (hlo n) hE hv))
  intro j i hi u hU
  have hw' := hu _ (hz n) u (by simpa [mem_ball] using (mem_ball.mp hU).le)
  obtain ⟨hI,hb'⟩ := H _ _ (hw n) (hl n) hn (P n) j i hi _ hw'
  simp_rw [poissonLeafColumn_eq_revisedCoreDifference]
  rw [← ofReal_integral_eq_lintegral_ofReal hI (.of_forall fun _ ↦ norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hb'

end NHBandPoisson

