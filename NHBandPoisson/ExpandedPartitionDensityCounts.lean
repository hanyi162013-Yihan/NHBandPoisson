module

public import NHBandPoisson.ExpandedPartitionDensityLimit
public import NHBandPoisson.PoissonPartitionWindowMass
public import NHBandPoisson.PartitionDiskRate

/-! Consequence for the one-point measures of X and the direct sum Y in
Section 7.3. The absolute error is proportional to the actual area of
the observation window, uniformly over all measurable subwindows. -/

@[expose] public noncomputable section

open Filter Metric MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

variable {δ R ε : ℝ}

private theorem expanded_partition_integral_le {d : ℂ → ℝ} (hd : Continuous d)
    {U : Set ℂ} (hU : MeasurableSet U) (hsub : U ⊆ closedBall 0 R) {D : ℝ}
    (h : ∀ u : ℂ, ‖u‖ ≤ R → |d u - D| < ε) :
    |(∫ u in U, d u) - D * volume.real U| ≤ ε * volume.real U := by
  have hf : volume U ≠ ∞ :=
    ne_top_of_le_ne_top (isCompact_closedBall (0:ℂ) R).measure_lt_top.ne (measure_mono hsub)
  have hi : IntegrableOn d U (volume : Measure ℂ) :=
    (hd.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hsub
  have he (c : ℝ) : (∫ _ in U, c) = c * volume.real U := by
    rw [setIntegral_const,smul_eq_mul,mul_comm]
  rw [← he D,← he ε,← integral_sub hi (integrableOn_const hf),← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (integrableOn_const hf)
  filter_upwards [ae_restrict_mem hU] with u hu
  rw [Real.norm_eq_abs]
  exact (h u (by simpa only [mem_closedBall,dist_zero_right] using hsub hu)).le

/-- Both the uncut ring and the cut matrix have intensity ν_W(z) in the
same coordinates √N (w−z), up to a uniform error ε per unit area. -/
theorem expanded_partition_density_counts (hδ : 0 < δ) (hδ' : δ < 1)
    (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ ∀ W L : ℕ, 1 ≤ W → ∀ P : OpenPathPartition L, P.minimumLength (M*W) →
      ∀ z ∈ bulk δ, ∀ U : Set ℂ, MeasurableSet U → U ⊆ closedBall 0 R →
      let s := Real.sqrt ((W*L:ℕ):ℝ)
      let a := bulkMeanDensityLimit W z * volume.real U
      |(∫ X : BandMatrix W L, (scaledBandWindowCount s z U X : ℝ) ∂matrixLaw W L) - a|
        ≤ ε * volume.real U ∧
      |(∫ X : BandMatrix W L, ∑ j, U.indicator (1 : ℂ → ℝ) (P.unfoldedRingLeafEigenvalues s z X j)
          ∂matrixLaw W L) - a| ≤ ε * volume.real U := by
  obtain ⟨M,hM,h⟩ := expanded_partition_density hδ hδ' hR hε
  refine ⟨M,hM,?_⟩
  intro W L hW P hP z hz U hU hsub s a
  have hp := P.le_length_of_minimumLength hP
  have hL := (Nat.le_mul_of_pos_right M hW).trans hp
  have hw := (Nat.le_mul_of_pos_left W hM).trans hp
  have hl := hM.trans_le hL
  have hN : (0:ℝ) < ((W*L:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hW hl
  have hs : 0<s := Real.sqrt_pos.mpr hN
  have hs₂ : s^2 = ((W*L:ℕ):ℝ) := Real.sq_sqrt hN.le
  constructor
  · rw [integral_scaledRingWindowCount_eq_density hW hl hs z hU,hs₂,div_self hN.ne',one_mul]
    have hd : Continuous (fun u ↦ (finiteRingDensity W L (z+u/(s:ℂ))).toReal) :=
      (continuous_finiteRingDensity_toReal hW hl).comp (continuous_const.add (continuous_id.div_const _))
    exact expanded_partition_integral_le hd hU hsub (D:=bulkMeanDensityLimit W z)
      (fun u hu ↦ (h W L L hW hL hw hp z hz u hu).1)
  · let b (j : P.Leaf) := ((W*P.leafLength j:ℕ):ℝ) / s^2
    have hb : ∑ j, b j = 1 := by
      unfold b
      rw [← Finset.sum_div,← Nat.cast_sum,← Finset.mul_sum,P.sum_leafLength,hs₂,div_self hN.ne']
    have hl' (j : P.Leaf) := P.leafLength_ge_of_minimumLength hP j
    have he (X : BandMatrix W L) :
        (∑ j, U.indicator (1:ℂ→ℝ) (P.unfoldedRingLeafEigenvalues s z X j)) =
          (P.unfoldedRingLeafWindowCountVector s z (fun _ : Unit ↦ U) X () : ℝ) :=
      (P.unfoldedRingLeafWindowCountVector_cast_eq_sum s z (fun _ ↦ U) X ()).symm
    simp_rw [he]
    rw [P.integral_unfoldedRingLeafWindowCountVector_eq_sum W s z (fun _ ↦ hU) ()]
    have ha : a = ∑ j, b j * a := by rw [← Finset.sum_mul,hb,one_mul]
    rw [ha,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g:=fun j ↦ b j * (ε * volume.real U)) ?_).trans_eq (by rw [← Finset.sum_mul,hb,one_mul]))
    intro j _
    have hj := (Nat.mul_pos hM hW).trans_le (hl' j)
    have hd : Continuous (fun u ↦ (finiteOpenDensity W (P.leafLength j) (z+u/(s:ℂ))).toReal) :=
      (continuous_finiteOpenDensity_toReal hW hj).comp (continuous_const.add (continuous_id.div_const _))
    have hb' : 0 ≤ b j := by unfold b; positivity
    rw [integral_scaledOpenWindowCount_eq_density hW hj hs z hU]
    change |b j * _ - b j * a| ≤ _
    rw [← mul_sub,abs_mul,abs_of_nonneg hb']
    exact mul_le_mul_of_nonneg_left (expanded_partition_integral_le hd hU hsub
      (D:=bulkMeanDensityLimit W z) (fun u hu ↦ (h W L _ hW hL hw (hl' j) z hz u hu).2)) hb'

/-- The estimate is simultaneous in the choice of partition, center and
window, even when all three vary with the size of the matrix. -/
theorem expanded_partition_density_counts_eventually {ι : Type*} {l : Filter ι} {W L m : ι → ℕ}
    (hδ : 0 < δ) (hδ' : δ < 1) (hR : 0 ≤ R) (hε : 0 < ε)
    (hw : ∀ᶠ i in l, 1 ≤ W i) (hm : Tendsto (fun i ↦ (m i:ℝ) / W i) l atTop) :
    ∀ᶠ i in l, ∀ P : OpenPathPartition (L i), P.minimumLength (m i) →
      ∀ z ∈ bulk δ, ∀ U : Set ℂ, MeasurableSet U → U ⊆ closedBall 0 R →
      let s := Real.sqrt ((W i*L i:ℕ):ℝ)
      let a := bulkMeanDensityLimit (W i) z * volume.real U
      |(∫ X : BandMatrix (W i) (L i), (scaledBandWindowCount s z U X : ℝ)
          ∂matrixLaw (W i) (L i)) - a| ≤ ε * volume.real U ∧
      |(∫ X : BandMatrix (W i) (L i), ∑ j, U.indicator (1 : ℂ → ℝ)
          (P.unfoldedRingLeafEigenvalues s z X j) ∂matrixLaw (W i) (L i)) - a| ≤ ε * volume.real U := by
  obtain ⟨M,_,h⟩ := expanded_partition_density_counts hδ hδ' hR hε
  filter_upwards [hw,hm.eventually_ge_atTop (M:ℝ)] with i hW he P hP
  have hW' : 0 < (W i:ℝ) := by exact_mod_cast hW
  have hmn : M * W i ≤ m i := by exact_mod_cast (le_div_iff₀ hW').mp he
  exact h _ _ hW P (P.minimumLength_mono hmn hP)

end NHBandPoisson
