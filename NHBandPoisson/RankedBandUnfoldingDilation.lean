module

public import NHBandPoisson.FiniteRadialReadoutDilation
public import NHBandPoisson.RingOpenOrderedSpectralCoupling

/-! A positive change of unfolding scale preserves the radial spectral
ordering, including the fixed rule for ties. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory
open scoped Topology

namespace NHBandPoisson

theorem rankedUnfoldedBandSpectrum_mul_scale {W L : ℕ} {r : ℝ} (hr : r ≠ 0)
    (s : ℝ) (z : ℂ) (A : BandMatrix W L) (q : ℕ) :
    rankedUnfoldedBandSpectrum (r * s) z A q = (r : ℂ) * rankedUnfoldedBandSpectrum s z A q := by
  let f (j : Fin (Fintype.card (Site W L))) := (s : ℂ) * (orderedEigenvalues A j - z)
  let g (j : Fin (Fintype.card (Site W L))) := ((r * s : ℝ) : ℂ) * (orderedEigenvalues A j - z)
  have hf : g = (fun j ↦ (r : ℂ) * f j) := by
    funext j
    simp only [g, Complex.ofReal_mul, f, mul_assoc]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  change finiteRankedReadout (fun j ↦ ‖g j‖) g 0 q = (r : ℂ) * finiteRankedReadout (fun j ↦ ‖f j‖) f 0 q
  rw [hf]
  exact finiteRankedReadout_norm_mul_nonzero f hr' q

theorem tendsto_rankedUnfoldedBandSpectrum_of_scaleFactor
    {W L : ℕ → ℕ} (A : ∀ n, BandMatrix (W n) (L n)) (z : ℕ → ℂ) (s r t : ℕ → ℝ)
    (hFactor : Tendsto r atTop (𝓝 1)) (ht : ∀ n, r n * s n = t n) {p : ℕ → ℂ}
    (h : Tendsto (fun n ↦ rankedUnfoldedBandSpectrum (s n) (z n) (A n)) atTop (𝓝 p)) :
    Tendsto (fun n ↦ rankedUnfoldedBandSpectrum (t n) (z n) (A n)) atTop (𝓝 p) := by
  apply tendsto_pi_nhds.mpr
  intro q
  have hR := (Complex.continuous_ofReal.continuousAt.tendsto.comp hFactor).mul (tendsto_pi_nhds.mp h q)
  rw [Complex.ofReal_one, one_mul] at hR
  refine hR.congr' ?_
  filter_upwards [hFactor.eventually (Ioi_mem_nhds zero_lt_one)] with n hn
  rw [← ht n, rankedUnfoldedBandSpectrum_mul_scale (Set.mem_Ioi.mp hn).ne']
  rfl

end NHBandPoisson
