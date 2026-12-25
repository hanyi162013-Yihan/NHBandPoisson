module

public import PeriodicBands.OriginalNoiseEnergyCutoff
public import PeriodicBands.OriginalBandEnergy

/-! # The physical original-matrix cutoff in (C.19)

The matrix entries are theta_ij xi_ij / sqrt(w), under their prescribed
original product law. Zero weights allow any deterministic subset of
entries. The exceptional probability tends uniformly to zero.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def scaledOriginalNoise (w : ℕ) (θ ξ : Fin w × Fin w → ℝ) : Matrix (Fin w) (Fin w) ℝ :=
  fun i j => θ (i, j) * ξ (i, j) / Real.sqrt w

theorem scaledOriginalNoise_normalized_energy (w : ℕ) (θ ξ : Fin w × Fin w → ℝ) :
    squaredFrobeniusEnergy (scaledOriginalNoise w θ ξ) / w = rawEnergyAverage w θ ξ := by
  simp only [squaredFrobeniusEnergy, scaledOriginalNoise, div_pow, mul_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ w), rawEnergyAverage,
    Fintype.sum_prod_type, ← Finset.sum_div]
  ring

theorem original_square_noise_energy_cutoff {F : Type*} [Fintype F]
    (laws : F → RealEntryLaw) {w : ℕ} (hw : 0 < w) (tags : Fin w × Fin w → F)
    (θ : Fin w × Fin w → ℝ) {B : ℝ} (hB : 0 ≤ B) (hθ : ∀ i, θ i ^ 2 ≤ B) :
    (Measure.pi (fun i => (laws (tags i)).law)).real
      {ξ | (B + 2) * w < squaredFrobeniusEnergy (scaledOriginalNoise w θ ξ)} ≤
      noiseEnergyFailureBudget laws B w := by
  have hWr : (0 : ℝ) < w := by exact_mod_cast hw
  have hSet : {ξ | (B + 2) * w < squaredFrobeniusEnergy (scaledOriginalNoise w θ ξ)} =
      {ξ | B + 2 < rawEnergyAverage w θ ξ} := by
    ext ξ
    change (B + 2) * w < squaredFrobeniusEnergy (scaledOriginalNoise w θ ξ) ↔
      B + 2 < rawEnergyAverage w θ ξ
    rw [← scaledOriginalNoise_normalized_energy, lt_div_iff₀ hWr]
  rw [hSet]
  exact original_noise_energy_probability_bound laws tags hw
    (by simp [Fintype.card_prod, pow_two]) θ hB hθ

theorem original_square_noise_uniform_vanishing_budget {F : Type*} [Fintype F]
    (laws : F → RealEntryLaw) (B : ℝ) (hB : 0 ≤ B) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
      ∀ w : ℕ, 0 < w → ∀ tags : Fin w × Fin w → F, ∀ θ : Fin w × Fin w → ℝ,
      (∀ i, θ i ^ 2 ≤ B) →
      (Measure.pi (fun i => (laws (tags i)).law)).real
        {ξ | (B + 2) * w < squaredFrobeniusEnergy (scaledOriginalNoise w θ ξ)} ≤ r w :=
  ⟨noiseEnergyFailureBudget laws B, noiseEnergyFailureBudget_tendsto_zero laws B,
    fun _ hw tags θ hθ => original_square_noise_energy_cutoff laws hw tags θ hB hθ⟩

end PeriodicBands
