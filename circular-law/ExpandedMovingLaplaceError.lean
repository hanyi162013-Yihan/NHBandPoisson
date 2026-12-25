module

public import ExpandedBorelLaplaceError
public import NHBandPoisson.ProportionalBandPoissonLaw
public import NHBandPoisson.LocalizedPoissonPointProcessLimit

/-! Laplace stability at arbitrary positive intensity. Normalize the
finite sampling measure by that intensity to use the unit-intensity
error estimate. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped NNReal ENNReal Topology CompactlySupported

namespace NHBandPoisson
namespace ExpandedBorelLaplace

variable {f g : ℂ → ℝ}

def intensityLaplace (p : ℝ) (f : ℂ → ℝ) :=
  Real.exp (-(p * ∫ x : ℂ, 1 - Real.exp (-f x)))

theorem intensity_error {p : ℝ} (hp : 0 < p)
    (hf : Measurable f) (hg : Measurable g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) :
    dist (intensityLaplace p f) (intensityLaplace p g) ≤
      p * ∫ x, discrepancy f g x := by
  let T (v : ℂ → ℝ) (x : ℂ) := 1 - Real.exp (-v x)
  have ht {v : ℂ → ℝ} (hv : ∀ x, 0 ≤ v x) (x : ℂ) : 0 ≤ T v x :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hv x)))
  have hi {v : ℂ → ℝ} (hv : Measurable v) (hc : HasCompactSupport v) (h₀ : ∀ x, 0 ≤ v x) :
      Integrable (T v) :=
    integrable_bounded (measurable_const.sub hv.neg.exp)
      (hc.comp_left (g:=fun t ↦ 1 - Real.exp (-t)) (by simp)) (ht h₀)
      (fun _ ↦ sub_le_self _ (Real.exp_nonneg _))
  rw [Real.dist_eq]
  refine (abs_exp_neg_sub_exp_neg_le (mul_nonneg hp.le (integral_nonneg (ht hf₀)))
    (mul_nonneg hp.le (integral_nonneg (ht hg₀)))).trans ?_
  rw [← mul_sub,abs_mul,abs_of_pos hp,← integral_sub (hi hf hfc hf₀) (hi hg hgc hg₀)]
  refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans_eq ?_) hp.le
  apply integral_congr_ae
  refine ae_of_all _ fun x ↦ ?_
  change |1 - Real.exp (-f x) - (1 - Real.exp (-g x))| = discrepancy f g x
  rw [sub_sub_sub_cancel_left,discrepancy,abs_sub_comm]

theorem integral_error_at_intensity {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) [IsFiniteMeasure μ] {Y : Ω → J → ℂ} (hY : Measurable Y)
    {p : ℝ} (hp : 0 < p)
    (hf : Measurable f) (hg : Measurable g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) {R : ℝ}
    (hs : tsupport (discrepancy f g) ⊆ closedBall 0 R)
    (h : ∀ U : Set ℂ, MeasurableSet U → U ⊆ closedBall 0 R →
      |(∫ ω, ∑ j, U.indicator (1:ℂ → ℝ) (Y ω j) ∂μ) - p * volume.real U| ≤ p * volume.real U) :
    dist (∫ ω, Real.exp (-(∑ j, f (Y ω j))) ∂μ)
      (∫ ω, Real.exp (-(∑ j, g (Y ω j))) ∂μ) ≤ 2 * (p * ∫ x, discrepancy f g x) := by
  let r : ℝ≥0 := ⟨p⁻¹,inv_nonneg.mpr hp.le⟩
  let ν := r • μ
  have he (H : Ω → ℝ) : (∫ x, H x ∂ν) = (∫ x, H x ∂μ) / p := by
    rw [show ν = r • μ from rfl,integral_smul_nnreal_measure,div_eq_inv_mul]
    rfl
  have hν (U) (hU : MeasurableSet U) (hs' : U ⊆ closedBall 0 R) :
      |(∫ ω, ∑ j, U.indicator (1:ℂ → ℝ) (Y ω j) ∂ν) - volume.real U| ≤ 1 * volume.real U := by
    rw [he,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul,mul_comm _ p]
    exact h U hU hs'
  have hh := integral_error ν hY hf hg hfc hgc hf₀ hg₀ hs hν
  rw [he,he,Real.dist_eq,← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp] at hh
  rw [Real.dist_eq]
  exact hh.trans_eq (by ring)

theorem continuous_laplace_of_weak {W L : ℕ → ℕ} (μ : ∀ n, Measure (BandMatrix (W n) (L n)))
    [∀ n, IsProbabilityMeasure (μ n)] (s : ℕ → ℝ) (z : ℕ → ℂ) (p : Ioi (0:ℝ))
    (h : Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (μ n) (s n) (z n))
      atTop (𝓝 (proportionalPlanarPoissonLaw p)))
    (hg : Continuous g) (hgc : HasCompactSupport g) (hg₀ : ∀ x, 0 ≤ g x) :
    Tendsto (fun n ↦ ∫ A, Real.exp (-(∑ j, g ((s n:ℂ) * (orderedEigenvalues A j - z n)))) ∂μ n)
      atTop (𝓝 (intensityLaplace (p:ℝ) g)) := by
  let t : PlanarLaplaceTest := ⟨⟨⟨g,hg⟩,hgc⟩,hg₀⟩
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h (bandPointProcessLaplaceTest t)
  change Tendsto (fun n ↦ ∫ a, (PlanarVagueMeasure.laplace a t : ℝ)
    ∂scaledBandSpectralPointProcessLaw (μ n) (s n) (z n)) atTop
      (𝓝 (∫ a, (PlanarVagueMeasure.laplace a t : ℝ) ∂proportionalPlanarPoissonLaw p)) at ht
  simp_rw [integral_scaledBandSpectralPointProcessLaw_laplace,
    integral_proportionalPlanarPoissonLaw_laplace] at ht
  exact ht

end ExpandedBorelLaplace
end NHBandPoisson
