module

public import NHBandPoisson.ExpandedPartitionDensity

/-! Literal λ* versions of Section 7.3, Step 3. In the growing-width
case the centers are arbitrary. At fixed width they converge to the
specified bulk point. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

variable {ι : Type*} {l : Filter ι} {W L m : ι → ℕ} {z : ι → ℂ} {δ R : ℝ}

theorem expanded_partition_density_limit (hδ : 0 < δ) (hδ' : δ < 1) (hR : 0 ≤ R)
    (hw : ∀ᶠ i in l, 1 ≤ W i) (hl : ∀ᶠ i in l, m i ≤ L i)
    (hm : Tendsto (fun i ↦ (m i:ℝ) / W i) l atTop) (hz : ∀ᶠ i in l, z i ∈ bulk δ)
    {d : ℝ} (hd : Tendsto (fun i ↦ bulkMeanDensityLimit (W i) (z i)) l (𝓝 d)) :
    ∀ ε>0, ∀ᶠ i in l, ∀ n : ℕ, m i ≤ n → ∀ u : ℂ, ‖u‖ ≤ R →
      let w := z i+u/(Real.sqrt ((W i*L i:ℕ):ℝ):ℂ)
      |(finiteRingDensity (W i) (L i) w).toReal - d| < ε ∧
      |(finiteOpenDensity (W i) n w).toReal - d| < ε := by
  intro ε hε
  filter_upwards [hz,Metric.tendsto_nhds.mp hd (ε/2) (half_pos hε),
    expanded_partition_density_eventually hδ hδ' hR (half_pos hε) hw hl hm] with i h₁ h₂ h₃
  intro n hn u hu
  rw [Real.dist_eq] at h₂
  have bridge (a : ℝ) (ha : |a-bulkMeanDensityLimit (W i) (z i)| < ε/2) :
      |a-d| < ε := (abs_sub_le _ _ _).trans_lt ((add_lt_add ha h₂).trans_eq (add_halves ε))
  exact (h₃ n hn _ h₁ u hu).imp (bridge _) (bridge _)

theorem expanded_partition_density_growing (hδ : 0 < δ) (hδ' : δ < 1) (hR : 0 ≤ R)
    (hw : Tendsto W l atTop) (hl : ∀ᶠ i in l, m i ≤ L i)
    (hm : Tendsto (fun i ↦ (m i:ℝ) / W i) l atTop) :
    ∀ ε>0, ∀ᶠ i in l, ∀ n : ℕ, m i ≤ n → ∀ v ∈ bulk δ, ∀ u : ℂ, ‖u‖ ≤ R →
      let w := v+u/(Real.sqrt ((W i*L i:ℕ):ℝ):ℂ)
      |(finiteRingDensity (W i) (L i) w).toReal - Real.pi⁻¹| < ε ∧
      |(finiteOpenDensity (W i) n w).toReal - Real.pi⁻¹| < ε := by
  intro ε hε
  have he := hw.eventually ((Metric.tendstoUniformlyOn_iff.mp
    (expandedBulkDensity_tendstoUniformlyOn hδ hδ')) (ε/2) (half_pos hε))
  filter_upwards [he,expanded_partition_density_eventually hδ hδ' hR (half_pos hε)
    (hw.eventually_ge_atTop 1) hl hm] with i h₁ h₂
  intro n hn v hv u hu
  have h := h₁ v hv
  rw [dist_comm,Real.dist_eq] at h
  have bridge (a : ℝ) (ha : |a-bulkMeanDensityLimit (W i) v| < ε/2) :
      |a-Real.pi⁻¹| < ε :=
    (abs_sub_le _ _ _).trans_lt ((add_lt_add ha h).trans_eq (add_halves ε))
  exact (h₂ n hn v hv u hu).imp (bridge _) (bridge _)

theorem expanded_partition_density_fixed (hδ : 0 < δ) (hδ' : δ < 1) (hR : 0 ≤ R)
    {W₀ : ℕ} (hw : 1 ≤ W₀) (hl : ∀ᶠ i in l, m i ≤ L i) (hm : Tendsto m l atTop)
    (hz : ∀ᶠ i in l, z i ∈ bulk δ) {v : ℂ} (hv : v ∈ bulk δ) (ht : Tendsto z l (𝓝 v)) :
    0 < bulkMeanDensityLimit W₀ v ∧
    ∀ ε>0, ∀ᶠ i in l, ∀ n : ℕ, m i ≤ n → ∀ u : ℂ, ‖u‖ ≤ R →
      let w := z i+u/(Real.sqrt ((W₀*L i:ℕ):ℝ):ℂ)
      |(finiteRingDensity W₀ (L i) w).toReal - bulkMeanDensityLimit W₀ v| < ε ∧
      |(finiteOpenDensity W₀ n w).toReal - bulkMeanDensityLimit W₀ v| < ε := by
  obtain ⟨a,ha,h⟩ := expandedBulkDensity_lower hδ hδ'
  refine ⟨ha.trans_le (h W₀ hw v hv),?_⟩
  have hW₀ : (0:ℝ)<W₀ := by exact_mod_cast hw
  have hm' : Tendsto (fun i ↦ (m i:ℝ) / W₀) l atTop :=
    (tendsto_natCast_atTop_atTop.comp hm).atTop_div_const hW₀
  have hd := (continuousOn_bulkMeanDensityLimit hw hδ hδ' v hv).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht,hz⟩)
  exact expanded_partition_density_limit (W:=fun _ ↦ W₀) hδ hδ' hR
    (Eventually.of_forall fun _ ↦ hw) hl hm' hz hd

end NHBandPoisson
