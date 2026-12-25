module

public import NHBandPoisson.VagueConfigurationDilation
public import NHBandPoisson.JointSpectralPointProcessLaw

/-! A center-dependent change of unfolding scale that tends to one
preserves vague convergence of the unfolded point configurations. -/

@[expose] public section

noncomputable section

open Filter Function
open scoped Topology

namespace NHBandPoisson

theorem tendsto_jointScaledBandConfiguration_of_scaleFactor
    {C : Type*} {W L : ℕ → ℕ} (A : ∀ n, BandMatrix (W n) (L n)) (v : ℕ → C → ℂ)
    (s r t : ℕ → C → ℝ) (hFactor : ∀ c, Tendsto (fun n ↦ r n c) atTop (𝓝 1))
    (ht : ∀ n c, r n c * s n c = t n c) {p : C → PlanarVagueMeasure}
    (h : Tendsto (fun n ↦ jointScaledBandConfiguration (s n) (v n) (A n)) atTop (𝓝 p)) :
    Tendsto (fun n ↦ jointScaledBandConfiguration (t n) (v n) (A n)) atTop (𝓝 p) := by
  apply tendsto_pi_nhds.mpr
  intro c
  let x n (j : Fin (Fintype.card (Site (W n) (L n)))) :=
    (s n c : ℂ) * (orderedEigenvalues (A n) j - v n c)
  have hVague : Tendsto (fun n ↦ PlanarVagueMeasure.ofFinite (x n)) atTop (𝓝 (p c)) := tendsto_pi_nhds.mp h c
  have hNative := PlanarVagueMeasure.tendsto_ofFinite_dilation_of_tendsto x hVague (hFactor c)
  refine hNative.congr fun n ↦ ?_
  change PlanarVagueMeasure.ofFinite (fun j ↦ (r n c : ℂ) * x n j) =
    PlanarVagueMeasure.ofFinite (fun j ↦ (t n c : ℂ) * (orderedEigenvalues (A n) j - v n c))
  congr 1
  funext j
  unfold x
  rw [← mul_assoc, ← Complex.ofReal_mul, ht]

end NHBandPoisson
