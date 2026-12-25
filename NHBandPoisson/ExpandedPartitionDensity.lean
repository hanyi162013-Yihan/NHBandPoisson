module

public import NHBandPoisson.ExpandedPartitionDensityModulus

/-! Uniform one-point inputs for the partition of Section 7.3. The open
length has no upper restriction. Both densities use the same spectral
parameter and the same width-dependent infinite-volume reference. -/

@[expose] public noncomputable section

open Filter Metric Set
open scoped Topology

namespace NHBandPoisson

variable {δ R ε : ℝ}

/-- Step 3 at the paper's scale √N, where N is the size of the original
ring, including in the argument of the open density. -/
theorem expanded_partition_density (hδ : 0 < δ) (hδ' : δ < 1) (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ ∀ W L n : ℕ, 1 ≤ W → M ≤ L → W ≤ L → M*W ≤ n →
      ∀ z ∈ bulk δ, ∀ u : ℂ, ‖u‖ ≤ R →
        let w := z+u/(Real.sqrt ((W*L:ℕ):ℝ):ℂ)
        |(finiteRingDensity W L w).toReal - bulkMeanDensityLimit W z| < ε ∧
        |(finiteOpenDensity W n w).toReal - bulkMeanDensityLimit W z| < ε := by
  obtain ⟨K,hK,θ,hθ,h⟩ := expanded_partition_density_near hδ hδ' hε
  have hs : Tendsto (fun M : ℕ ↦ Real.sqrt (M:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨M,hM,hr⟩ := ((eventually_ge_atTop K).and (hs.eventually (eventually_gt_atTop (R/θ)))).exists
  have hp := hK.trans_le hM
  have hs₀ : 0 < Real.sqrt (M:ℝ) := by positivity
  have hR₀ : R/Real.sqrt (M:ℝ) < θ :=
    (div_lt_iff₀ hs₀).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hθ).mp hr)
  refine ⟨M,hp,?_⟩
  intro W L n hW hL hw hn z hz u hu
  have hN : M ≤ W*L := hL.trans (Nat.le_mul_of_pos_left _ hW)
  have hs' := Real.sqrt_le_sqrt (Nat.cast_le (α:=ℝ) |>.mpr hN)
  apply h W L n hW (hM.trans hL) hw ((Nat.mul_le_mul_right _ hM).trans hn) z hz
  rw [dist_eq_norm,add_sub_cancel_left,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (div_le_div_of_nonneg_right hu (Real.sqrt_nonneg _)).trans_lt
    ((div_le_div_of_nonneg_left hR hs₀ hs').trans_lt hR₀)

/-- A moving lower bound for path lengths suffices. The condition on the
aspect ratio already forces the ring size to diverge. -/
theorem expanded_partition_density_eventually {ι : Type*} {l : Filter ι} {W L m : ι → ℕ}
    (hδ : 0 < δ) (hδ' : δ < 1) (hR : 0 ≤ R) (hε : 0 < ε)
    (hw : ∀ᶠ i in l, 1 ≤ W i) (hl : ∀ᶠ i in l, m i ≤ L i)
    (hm : Tendsto (fun i ↦ (m i:ℝ) / W i) l atTop) :
    ∀ᶠ i in l, ∀ n : ℕ, m i ≤ n → ∀ z ∈ bulk δ, ∀ u : ℂ, ‖u‖ ≤ R →
      let w := z+u/(Real.sqrt ((W i*L i:ℕ):ℝ):ℂ)
      |(finiteRingDensity (W i) (L i) w).toReal - bulkMeanDensityLimit (W i) z| < ε ∧
      |(finiteOpenDensity (W i) n w).toReal - bulkMeanDensityLimit (W i) z| < ε := by
  obtain ⟨M,hM,h⟩ := expanded_partition_density hδ hδ' hR hε
  filter_upwards [hw,hl,hm.eventually_ge_atTop (M:ℝ)] with i hW hL he n hn
  have hW' : 0 < (W i:ℝ) := by exact_mod_cast hW
  have hmn : M * W i ≤ m i := by exact_mod_cast (le_div_iff₀ hW').mp he
  have hml := hmn.trans hL
  exact h _ _ _ hW ((Nat.le_mul_of_pos_right _ hW).trans hml)
    ((Nat.le_mul_of_pos_left _ hM).trans hml) (hmn.trans hn)

end NHBandPoisson
