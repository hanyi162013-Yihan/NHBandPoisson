module

public import NHBandPoisson.ExpandedPoissonMarked

/-! The derivative tail at a single prescribed eigenvalue. Its conditional
probability given the matrix is bounded by one and invariant under simultaneous
translation of the eigenvalue and the diagonal. This permits the passage from
disk averages to the pointwise spectral kernel, even for the discontinuous test. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

namespace NHBandPoisson.ExpandedPoisson

variable {W n : ℕ}

def derivativeShare (z : ℂ) (b : ℝ) (X : BandMatrix W n) : ℝ≥0∞ :=
  ENNReal.ofReal ((∑ i, if B z (X,i) < b*W then poissonOpenMark X z i else 0) /
    ∑ i, poissonOpenMark X z i)

theorem measurable_derivativeShare (z : ℂ) (b : ℝ) :
    Measurable (derivativeShare (W:=W) (n:=n) z b) := by
  have hm (i : Site W n) : Measurable (fun X ↦ poissonOpenMark X z i) :=
    (measurable_probeRowWeight i z).ennreal_toReal
  apply ENNReal.measurable_ofReal.comp
  refine Measurable.div ?_ (Finset.measurable_fun_sum _ fun i _ ↦ hm i)
  refine Finset.measurable_fun_sum _ fun i _ ↦ ?_
  have hB : Measurable (fun X ↦ B z (X,i)) := (measurable_B z).comp
    (measurable_id.prodMk measurable_const)
  exact Measurable.ite (measurableSet_lt hB measurable_const) (hm i) measurable_const

theorem derivativeShare_le_one (z : ℂ) (b : ℝ) (X : BandMatrix W n) :
    derivativeShare z b X ≤ 1 := by
  apply ENNReal.ofReal_le_one.mpr
  have h : 0 ≤ ∑ i, poissonOpenMark X z i := Finset.sum_nonneg fun i _ ↦
    poissonOpenMark_nonneg _ _ _
  rcases h.eq_or_lt with h|h
  · rw [← h,div_zero]
    exact zero_le_one
  apply (div_le_one h).mpr
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split
  · exact le_rfl
  · exact poissonOpenMark_nonneg _ _ i

theorem derivativeShare_shift (z : ℂ) (b : ℝ) (X : BandMatrix W n) :
    derivativeShare z b X = derivativeShare 0 b (X-z • 1) := by
  unfold derivativeShare B probeInverseRootMark
  simp_rw [poissonOpenMark_shift X z]

theorem derivativeShare_normalized (hW : 0<W) (j : Site W n) (z : ℂ) (b : ℝ)
    (X : BandMatrix W n) (hX : (z,X) ∈ boxSpectralRegularSet W n) :
    derivativeShare z b X =
      (∑ i, probeRowWeight i z X * {p | B z p < b*W}.indicator (fun _ ↦ (1:ℝ≥0∞)) (X,i)) *
        (boxTotalSpectralMark OpenAdjacent X z)⁻¹ := by
  have hr (i : Site W n) : ENNReal.ofReal (poissonOpenMark X z i) = probeRowWeight i z X :=
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hΓ : ENNReal.ofReal (∑ i, poissonOpenMark X z i) = boxTotalSpectralMark OpenAdjacent X z := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ poissonOpenMark_nonneg _ _ i)]
    exact Finset.sum_congr rfl fun i _ ↦ hr i
  have h0 : 0 < ∑ i, poissonOpenMark X z i := ENNReal.ofReal_pos.mp (by
    rw [hΓ]
    exact pos_iff_ne_zero.mpr (boxTotalSpectralMark_ne_zero_of_regular OpenAdjacent hW
      (fun _ ↦ Or.inl rfl) X z j hX))
  rw [derivativeShare,ENNReal.ofReal_div_of_pos h0,hΓ,div_eq_mul_inv,
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ ite_nonneg (poissonOpenMark_nonneg _ _ i) le_rfl]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : B z (X,i) < b*W <;> simp [Set.indicator,hi,hr]

theorem U_derivative (hW : 0<W) (hn : 0<n) (j : Site W n) (z : ℂ) (b : ℝ) :
    U j z {p | B z p < b*W} = ENNReal.ofReal Real.pi *
      (finiteOpenDensity W n z * (∫⁻ X, derivativeShare 0 b (X-z • 1)
        ∂openPointwiseSpectralMatrixKernel j z)) := by
  have hs : MeasurableSet {p : Marked W n | B z p < b*W} :=
    measurableSet_lt (measurable_B z) measurable_const
  have hf : Measurable ({p : Marked W n | B z p < b*W}.indicator (1 : Marked W n → ℝ≥0∞)) :=
    measurable_const.indicator hs
  rw [← lintegral_indicator_one hs,lintegral_U j z hf,← mul_assoc]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_openPointwiseSpectralMatrixKernel_regular hW hn j z] with X hX
  exact ((derivativeShare_shift z b X).symm.trans
    (derivativeShare_normalized hW j z b X hX)).symm

theorem U_derivative_le_of_disk (hW : 0<W) (hn : 0<n) (j : Site W n)
    {δ δ' b C : ℝ} (hδ : δ < δ') (hC : 0 ≤ C)
    (h : ∀ z : ℂ, ∀ r > 0, ball z r ⊆ bulk δ →
      (∫⁻ p in openSpectralDiskEvent z r, poissonDerivativeShare p b ∂openSpectralCountingLaw W n) ≤
        ENNReal.ofReal (C*((W*n:ℕ):ℝ)) * volume (ball z r))
    {z : ℂ} (hz : z ∈ bulk δ') :
    U j z {p | B z p < b*W} ≤ ENNReal.ofReal (Real.pi*C) := by
  rw [U_derivative hW hn,ENNReal.ofReal_mul Real.pi_pos.le]
  exact mul_le_mul_right (poisson_open_slice_le_of_disk hW hn j (measurable_derivativeShare 0 b)
    (derivativeShare_le_one 0 b) (measurable_poissonDerivativeShare b) (fun p ↦
      derivativeShare_shift _ _ _) hδ hC h hz) _

end NHBandPoisson.ExpandedPoisson
