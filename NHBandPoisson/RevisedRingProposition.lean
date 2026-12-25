module

public import NHBandPoisson.RevisedOpenDensityRate
public import NHBandPoisson.RevisedRingDensityRate

/-! Proposition C.1. Here n is the number of blocks and the matrix has
nW sites. The two densities can also be unfolded together at the actual
width, even for sequences alternating between fixed and growing widths. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

variable {δ : ℝ}

section Asymptotics

variable {ι : Type*} {l : Filter ι} {W n : ι → ℕ}

private theorem eventually_width_le_blocks
    (h : Tendsto (fun i ↦ (n i:ℝ)/W i) l atTop) :
    ∀ᶠ i in l, 1 ≤ W i ∧ W i ≤ n i := by
  filter_upwards [h.eventually_ge_atTop 1] with i hi
  have hw : 1 ≤ W i := by
    by_contra! hsmall
    norm_num [show W i = 0 by omega] at hi
  have hw' : 0 < (W i:ℝ) := by exact_mod_cast hw
  rw [le_div_iff₀ hw',one_mul] at hi
  exact ⟨hw,Nat.cast_le.mp hi⟩

/-- In Proposition C.1 the upper bound on n already forces width growth.
Indeed n/W ≤ W as soon as 1 ≤ W and n ≤ W^(5/3). -/
theorem tendsto_width_of_column_range
    (h : Tendsto (fun i ↦ (n i:ℝ)/W i) l atTop)
    (hcap : ∀ᶠ i in l, (n i:ℝ) ≤ (W i:ℝ)^(5/3:ℝ)) :
    Tendsto W l atTop := by
  apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
  refine tendsto_atTop_mono' l ?_ h
  filter_upwards [eventually_width_le_blocks h,hcap] with i hi hn
  have hw : 1 ≤ (W i:ℝ) := by exact_mod_cast hi.1
  rw [div_le_iff₀ (zero_lt_one.trans_le hw),← sq,← Real.rpow_natCast]
  exact hn.trans (Real.rpow_le_rpow_of_exponent_le hw (by norm_num))

/-- For growing widths the limiting intensity is uniform on either graph.
There is no upper bound on the number of blocks. -/
theorem expandedBoth_tendstoUniformlyOn (hδ : 0 < δ) (hδ' : δ < 1)
    (hw : Tendsto W l atTop) (h : Tendsto (fun i ↦ (n i:ℝ)/W i) l atTop) :
    TendstoUniformlyOn (fun i z ↦ (finiteRingDensity (W i) (n i) z).toReal)
      (fun _ ↦ Real.pi⁻¹) l (bulk δ) ∧
    TendstoUniformlyOn (fun i z ↦ (finiteOpenDensity (W i) (n i) z).toReal)
      (fun _ ↦ Real.pi⁻¹) l (bulk δ) :=
  ⟨expandedRing_tendstoUniformlyOn hδ hδ' hw ((eventually_width_le_blocks h).mono fun _ hi ↦ hi.2),
    expandedOpen_tendstoUniformlyOn hδ hδ' hw h⟩

/-- The periodic relative error tends to zero uniformly for all
1 ≤ W ≤ n as the number n of blocks tends to infinity. -/
theorem expandedRing_unfoldedDensity (hδ : 0 < δ) (hδ' : δ < 1)
    (hn : Tendsto n l atTop) (hw : ∀ᶠ i in l, 1 ≤ W i ∧ W i ≤ n i) :
    TendstoUniformlyOn
      (fun i z ↦ (finiteRingDensity (W i) (n i) z).toReal / bulkMeanDensityLimit (W i) z)
      (fun _ ↦ 1) l (bulk δ) := by
  obtain ⟨c,hc,hl⟩ := expandedBulkDensity_lower hδ hδ'
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hw,hn.eventually (expandedRing_uniform_approximation hδ hδ' (mul_pos hε hc))]
    with i hi he z hz
  have hν := hl _ hi.1 z hz
  have hp := hc.trans_le hν
  rw [dist_comm,Real.dist_eq,div_sub_one hp.ne',abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  exact (he _ hi.1 hi.2 z hz).trans_le (mul_le_mul_of_nonneg_left hν hε.le)

/-- On both graphs the unfolded per-site intensity tends to one uniformly
throughout the bulk. The width need not have a limit. -/
theorem expandedBoth_unfoldedDensity (hδ : 0 < δ) (hδ' : δ < 1)
    (h : Tendsto (fun i ↦ (n i:ℝ)/W i) l atTop) :
    TendstoUniformlyOn
      (fun i z ↦ (finiteRingDensity (W i) (n i) z).toReal / bulkMeanDensityLimit (W i) z)
      (fun _ ↦ 1) l (bulk δ) ∧
    TendstoUniformlyOn
      (fun i z ↦ (finiteOpenDensity (W i) (n i) z).toReal / bulkMeanDensityLimit (W i) z)
      (fun _ ↦ 1) l (bulk δ) := by
  have hw := eventually_width_le_blocks h
  have hn : Tendsto n l atTop := by
    apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
    refine tendsto_atTop_mono' l ?_ h
    filter_upwards [hw] with i hi
    exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hi.1)
  exact ⟨expandedRing_unfoldedDensity hδ hδ' hn hw,
    expandedOpen_unfoldedDensity hδ hδ' (hw.mono fun _ hi ↦ hi.1) h⟩

end Asymptotics

/-- Proposition C.1, including (1.2). The hypothesis n ≤ W^(5/3)
is only required eventually. -/
theorem expandedPropositionC_1 :
    ExpandedBulkDensityRate bulkMeanDensityLimit ∧
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W n : ℕ → ℕ,
      Tendsto (fun i ↦ (n i:ℝ)/W i) atTop atTop →
      (∀ᶠ i in atTop, (n i:ℝ) ≤ (W i:ℝ)^(5/3:ℝ)) →
      TendstoUniformlyOn (fun i z ↦ (finiteRingDensity (W i) (n i) z).toReal)
        (fun _ ↦ Real.pi⁻¹) atTop (bulk δ) ∧
      TendstoUniformlyOn (fun i z ↦ (finiteOpenDensity (W i) (n i) z).toReal)
        (fun _ ↦ Real.pi⁻¹) atTop (bulk δ) :=
  ⟨expandedBulkDensityRate,fun _ hδ hδ' _ _ h hcap ↦
    expandedBoth_tendstoUniformlyOn hδ hδ' (tendsto_width_of_column_range h hcap) h⟩

/-- Both versions in the scaling of Theorem 1.3. The extra condition
W → ∞ is used only for the intensity in the original coordinates. -/
theorem expandedBoth_fullRange (hδ : 0 < δ) (hδ' : δ < 1)
    {W n : ℕ → ℕ} (hw : ∀ i, 1 ≤ W i) (hn : ∀ i, 1 ≤ n i)
    (h : Tendsto (fun i ↦ (W i:ℝ) / Real.sqrt ((W i*n i:ℕ):ℝ)) atTop (𝓝 0)) :
    TendstoUniformlyOn
      (fun i z ↦ (finiteRingDensity (W i) (n i) z).toReal / bulkMeanDensityLimit (W i) z)
      (fun _ ↦ 1) atTop (bulk δ) ∧
    TendstoUniformlyOn
      (fun i z ↦ (finiteOpenDensity (W i) (n i) z).toReal / bulkMeanDensityLimit (W i) z)
      (fun _ ↦ 1) atTop (bulk δ) ∧
    (Tendsto W atTop atTop →
      TendstoUniformlyOn (fun i z ↦ (finiteRingDensity (W i) (n i) z).toReal)
        (fun _ ↦ Real.pi⁻¹) atTop (bulk δ) ∧
      TendstoUniformlyOn (fun i z ↦ (finiteOpenDensity (W i) (n i) z).toReal)
        (fun _ ↦ Real.pi⁻¹) atTop (bulk δ)) := by
  have hs := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp (tendsto_poissonAspectRoot hw hn h)
  have hr : Tendsto (fun i ↦ (n i:ℝ)/W i) atTop atTop :=
    hs.congr' (Eventually.of_forall fun i ↦ poissonAspectRoot_sq (hw i) (n i))
  obtain ⟨h₁,h₂⟩ := expandedBoth_unfoldedDensity hδ hδ' hr
  exact ⟨h₁,h₂,fun hW ↦ expandedBoth_tendstoUniformlyOn hδ hδ' hW hr⟩

end NHBandPoisson
