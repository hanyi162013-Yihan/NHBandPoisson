module

public import NHBandPoisson.ExpandedPoissonSlice
public import NHBandPoisson.PointwiseWeightedSpectralSlice

/-! The two measures of Section 7.1 on matrices with a marked row at a
fixed spectral parameter. The chart site j can be chosen arbitrarily. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace NHBandPoisson.ExpandedPoisson

variable {W n : ℕ}

abbrev Marked (W n : ℕ) := BandMatrix W n × Site W n

def Γ (z : ℂ) (p : Marked W n) : ℝ≥0∞ := boxTotalSpectralMark OpenAdjacent p.1 z

def B (z : ℂ) (p : Marked W n) : ℝ := probeInverseRootMark p.2 (z,p.1)

theorem measurable_Γ (z : ℂ) : Measurable (Γ (W:=W) (n:=n) z) :=
  Finset.measurable_fun_sum _ fun i _ ↦ (measurable_probeRowWeight i z).comp measurable_fst

theorem measurable_B (z : ℂ) : Measurable (B (W:=W) (n:=n) z) :=
  measurable_from_prod_countable_left fun i ↦
    (measurable_probeInverseRootMark i).comp (measurable_const.prodMk measurable_id)

/-- The measure with row weight ωᵢ, normalized by the number of sites. -/
def M (j : Site W n) (z : ℂ) : Measure (Marked W n) :=
  (ENNReal.ofReal Real.pi * finiteOpenDensity W n z) •
    ∑ i, ((openPointwiseSpectralMatrixKernel j z).withDensity (probeRowWeight i z)).map
      (fun X ↦ (X,i))

/-- The measure with the same spectral marginal as πν Q and mark probabilities ωᵢ/Γ. -/
def U (j : Site W n) (z : ℂ) : Measure (Marked W n) :=
  (M j z).withDensity (fun p ↦ (Γ z p)⁻¹)

theorem M_independent (hW : 0<W) (hn : 0<n) (i j : Site W n) (z : ℂ) :
    M i z = M j z := by
  unfold M
  rw [openPointwiseSpectralMatrixKernel_eq hW hn i j]

theorem U_independent (hW : 0<W) (hn : 0<n) (i j : Site W n) (z : ℂ) :
    U i z = U j z := by
  rw [U,U,M_independent hW hn i j]

theorem lintegral_M (j : Site W n) (z : ℂ) {f : Marked W n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂M j z) = ENNReal.ofReal Real.pi * finiteOpenDensity W n z *
      (∫⁻ X, ∑ i, probeRowWeight i z X * f (X,i) ∂openPointwiseSpectralMatrixKernel j z) := by
  have h (i : Site W n) : Measurable (fun X ↦ f (X,i)) :=
    hf.comp (measurable_id.prodMk measurable_const)
  have hm (i : Site W n) : Measurable (fun X ↦ probeRowWeight i z X * f (X,i)) :=
    (measurable_probeRowWeight i z).mul (h i)
  rw [M,lintegral_smul_measure,smul_eq_mul,lintegral_finsetSum_measure,lintegral_finsetSum _
    (fun i _ ↦ hm i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hmap : Measurable (fun X : BandMatrix W n ↦ (X,i)) := measurable_id.prodMk measurable_const
  rw [lintegral_map hf hmap,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_probeRowWeight i z) (h i)]
  rfl

theorem lintegral_U (j : Site W n) (z : ℂ) {f : Marked W n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂U j z) = ENNReal.ofReal Real.pi * finiteOpenDensity W n z *
      (∫⁻ X, (∑ i, probeRowWeight i z X * f (X,i)) * (boxTotalSpectralMark OpenAdjacent X z)⁻¹
        ∂openPointwiseSpectralMatrixKernel j z) := by
  have hm : Measurable (fun p : Marked W n ↦ (Γ z p)⁻¹) := (measurable_Γ z).inv
  have hm' : Measurable (fun p ↦ (Γ z p)⁻¹ * f p) := hm.mul hf
  rw [U,lintegral_withDensity_eq_lintegral_mul _ hm hf]
  simp only [Pi.mul_apply]
  rw [lintegral_M j z hm']
  congr 1
  apply lintegral_congr
  intro X
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Γ]; ac_rfl

theorem M_projection (hW : 0<W) (hn : 0<n) (j : Site W n) (z : ℂ) :
    (M j z).map Prod.fst = ENNReal.ofReal Real.pi • boxSigma (probeOpenSupport W n) z := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hm : Measurable (fun X : BandMatrix W n ↦ boxTotalSpectralMark OpenAdjacent X z) :=
    Finset.measurable_fun_sum _ fun i _ ↦ measurable_probeRowWeight i z
  unfold probeOpenSupport
  have hf' : Measurable (fun p : Marked W n ↦ f p.1) := hf.comp measurable_fst
  rw [lintegral_map hf measurable_fst,lintegral_M j z hf',
    openSigma_eq_weighted_pointwiseKernel hW hn j,lintegral_smul_measure,lintegral_smul_measure,
    smul_eq_mul,smul_eq_mul,lintegral_withDensity_eq_lintegral_mul _ hm hf,mul_assoc]
  simp_rw [← Finset.sum_mul]
  rfl

theorem U_projection (hW : 0<W) (hn : 0<n) (j : Site W n) (z : ℂ) :
    (U j z).map Prod.fst = (ENNReal.ofReal Real.pi * finiteOpenDensity W n z) •
      openPointwiseSpectralMatrixKernel j z := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hf' : Measurable (fun p : Marked W n ↦ f p.1) := hf.comp measurable_fst
  rw [lintegral_map hf measurable_fst,lintegral_U j z hf',
    lintegral_smul_measure,smul_eq_mul]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_openPointwiseSpectralMatrixKernel_regular hW hn j z] with X hX
  rw [← Finset.sum_mul,mul_right_comm]
  have h0 := boxTotalSpectralMark_ne_zero_of_regular OpenAdjacent hW
    (fun _ ↦ Or.inl rfl) X z j hX
  exact (congrArg (fun t ↦ t * f X) (ENNReal.mul_inv_cancel h0
    (boxTotalSpectralMark_ne_top OpenAdjacent X z))).trans (one_mul _)

theorem M_univ (hW : 0<W) (hn : 0<n) (j : Site W n) (z : ℂ) : M j z univ ≤ 1 := by
  have h := congrArg (fun μ : Measure (BandMatrix W n) ↦ μ univ) (M_projection hW hn j z)
  rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,Measure.smul_apply,
    smul_eq_mul,boxSigma_univ_eq_markedDensity] at h
  rw [h]
  refine (mul_le_mul_right (boxMarkedDensity_one_le _ hW hn z) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul Real.pi_pos.le,mul_one_div_cancel Real.pi_ne_zero,ENNReal.ofReal_one]

theorem derivative_mean (hW : 0<W) (hn : 0<n) (j : Site W n) (z : ℂ) :
    ((W*n:ℕ):ℝ≥0∞) * (∫⁻ p, ENNReal.ofReal (B z p) ∂M j z) = probeDerivativeSum W n z := by
  rw [lintegral_M j z (measurable_B z).ennreal_ofReal,probeDerivativeSum_eq hW hn j,
    probeOpenIntensity,lintegral_smul_measure,smul_eq_mul]
  simp_rw [B,probeRowWeight_mul_inverse_root]
  ac_rfl

end NHBandPoisson.ExpandedPoisson
