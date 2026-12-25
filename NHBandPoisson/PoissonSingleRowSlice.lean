module

public import NHBandPoisson.PoissonOpenShift
public import NHBandPoisson.RowSpectralSliceContinuity
public import NHBandPoisson.PointwiseSpectralDisintegration
public import NHBandPoisson.GammaAdjugateMark
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! Section 7.1. Row averaging on an individual spectral slice.
Continuous shifted tests promote equality of the integrated laws
to equality at every spectral parameter. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

def probeRowWeight (i : Site W n) (z : ℂ) (X : BandMatrix W n) :=
  gaussianRowSpectralMark W X z i (probeOpenEmbedding i)

theorem measurable_probeRowWeight (i : Site W n) (z : ℂ) :
    Measurable (probeRowWeight i z) := by
  have h := (measurable_gaussianRowSpectralMark i (probeOpenEmbedding i)).comp
    (measurable_id (α := BandMatrix W n) |>.prodMk (measurable_const (a := z)))
  unfold probeRowWeight
  simpa only [Function.comp_def,id_eq] using h

theorem probeRowWeight_shift (i : Site W n) (z : ℂ) (X : BandMatrix W n) :
    probeRowWeight i z X = probeRowWeight i 0 (X - z • 1) := by
  simp only [probeRowWeight,gaussianRowSpectralMark,pinDiagonalResidueWeight_eq_projector,
    norm_spectralResidueProjector_eq_shiftedAdjugate,gaussianRowSpectralVariance,
    pinnedRowCandidate,shiftedBandMatrix,zero_smul,sub_zero]

theorem probeRow_integral_identity (hW : 0 < W) (hn : 0 < n) (i j : Site W n)
    {H F : ℂ × BandMatrix W n → ℝ≥0∞} (hH : Measurable H) (hF : Measurable F)
    (he : ∀ z A, probeRowWeight i z A * H (z,A) = F (z,A)) (S : Set ℂ) (hS : MeasurableSet S) :
    ((W*n:ℕ):ℝ≥0∞)⁻¹ * (∫⁻ z in S, boxRowMarkedDensity (probeOpenSupport W n) i H z) =
      ∫⁻ z in S, finiteOpenDensity W n z * ∫⁻ A, F (z,A) ∂openPointwiseSpectralMatrixKernel j z := by
  let I : Set (ℂ × BandMatrix W n) := Prod.fst ⁻¹' S
  have hI : MeasurableSet I := measurable_fst hS
  have hL := lintegral_openRowMarkedSpectralSum hW i (hH.indicator hI)
  rw [boxRowMarkedDensity_first_indicator,lintegral_indicator hS] at hL
  have hR := lintegral_openPointwiseSpectralMatrixKernel hW hn j (hF.indicator hI)
  have hs (A : BandMatrix W n) :
      boxRowMarkedSpectralSum (probeOpenSupport W n) i (I.indicator H) A =
        ∑ k, I.indicator F (orderedEigenvalues A k,A) := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : (orderedEigenvalues A k,A) ∈ I
    · simp only [indicator_of_mem hk]
      exact he _ _
    simp only [indicator_of_notMem hk,mul_zero]
  have ht (z : ℂ) : finiteOpenDensity W n z *
      (∫⁻ A, I.indicator F (z,A) ∂openPointwiseSpectralMatrixKernel j z) =
      S.indicator (fun w ↦ finiteOpenDensity W n w *
        ∫⁻ A, F (w,A) ∂openPointwiseSpectralMatrixKernel j w) z := by
    by_cases hz : z ∈ S <;> simp [I,indicator,hz]
  rw [← hL]
  simp_rw [hs]
  simp_rw [ht] at hR
  rw [lintegral_indicator hS] at hR
  exact hR

set_option maxHeartbeats 600000 in
theorem probeRow_shifted_identity (hW : 0 < W) (hn : 0 < n) (i j : Site W n)
    {H F : BandMatrix W n → ℝ≥0∞} (hH : Measurable H) (hF : Measurable F)
    (hb : ∀ A, H A ≤ 1) (hf : ∀ A, F A ≤ 1)
    (he : ∀ A, probeRowWeight i 0 A * H A = F A) (z : ℂ) :
    ((W*n:ℕ):ℝ≥0∞)⁻¹ * (∫⁻ A, H (A-z • 1) ∂boxRowSpectralSlice (probeOpenSupport W n) i z) =
      finiteOpenDensity W n z * ∫⁻ A, F (A-z • 1) ∂openPointwiseSpectralMatrixKernel j z := by
  let P := probeOpenSupport W n
  let T (p : ℂ × BandMatrix W n) := p.2 - p.1 • 1
  have hT : Measurable T := (continuous_snd.sub (continuous_fst.smul continuous_const)).measurable
  have hN : ((W*n:ℕ):ℝ≥0∞)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (by exact_mod_cast (Nat.mul_pos hW hn).ne')
  have hL := (ENNReal.continuous_const_mul hN).comp
    (continuous_lintegral_boxRowSpectralSlice_shift P hW (fun _ ↦ Or.inl rfl) i hH hb)
  have hR := continuous_openPointwiseSpectralMatrixKernel_weightedShiftTest hW hn j hF hf
  refine congrFun (Measure.eq_of_ae_eq
    (ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (μ := (volume : Measure ℂ)) hL.measurable hR.measurable ?_) hL hR) z
  intro S hS _
  have hleft (w : ℂ) : (∫⁻ A, H (A-w • 1) ∂boxRowSpectralSlice P i w) =
      boxRowMarkedDensity P i (H ∘ T) w := lintegral_boxRowSpectralSlice P i w (hH.comp hT)
  simp only [Function.comp_apply]
  simp_rw [hleft]
  rw [lintegral_const_mul' _ _ hN]
  apply probeRow_integral_identity hW hn i j (hH.comp hT) (hF.comp hT) _ S hS
  intro w A
  rw [probeRowWeight_shift]
  exact he _

end NHBandPoisson

