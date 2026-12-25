module

public import NHBandPoisson.CrossoverArcBridgeMeshBorderL1

/-! The higher moments of the finite ideal determinant pass to the
continuum response. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

private theorem crossoverArc_memLp_and_lpNorm_of_ae_tendsto {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {p : ℝ≥0∞} {F : ℕ→X→ℂ} {G : X→ℂ} {C : ℝ}
    (hF : ∀ n, MemLp (F n) p μ ∧ lpNorm (F n) p μ≤C)
    (hPt : ∀ᵐ x ∂μ, Tendsto (F · x) atTop (𝓝 (G x))) : MemLp G p μ ∧ lpNorm G p μ≤C := by
  have hC : 0≤C := lpNorm_nonneg.trans (hF 0).2
  have hMeasures (n : ℕ) : AEStronglyMeasurable (F n) μ := (hF n).1.aestronglyMeasurable
  have hG : AEStronglyMeasurable G μ := aestronglyMeasurable_of_tendsto_ae atTop hMeasures hPt
  have hBound (n : ℕ) : eLpNorm (F n) p μ≤ENNReal.ofReal C := by
    rw [← ofReal_lpNorm (hF n).1]
    exact ENNReal.ofReal_le_ofReal (hF n).2
  have h := Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hBound) hMeasures hG hPt
  refine ⟨h.trans_lt ENNReal.ofReal_lt_top,?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hC)

theorem memLp_and_lpNorm_crossoverArcBridgeResponse_nat_le {T : ℝ} (hT : 0≤T)
    (r s : ℂ) (hrs : r*s≠0) (d : ℝ) (m : ℤ) (k : ℕ) (hk : 1≤k) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverBrownianBridgePathLaw T)
    let F := crossoverArcBridgeResponse r s d m
    MemLp F (k:ℝ≥0∞) μ ∧ lpNorm F (k:ℝ≥0∞) μ≤
      ‖(r*s)⁻¹‖*(2*Real.exp (T/8*k)*Real.exp (1+‖r*s‖)+Real.exp ‖r*s‖+1) :=
  crossoverArc_memLp_and_lpNorm_of_ae_tendsto
    (fun n ↦ memLp_and_lpNorm_crossoverArcBridgeMeshBorder_nat_le hT r s hrs d n m k hk)
    (Eventually.of_forall (tendsto_det_crossoverArcBridgeMeshBorder r s hrs d m))

theorem memLp_and_lpNorm_crossoverArcBridgeResponse_zero_nat_le {T : ℝ} (hT : 0≤T)
    (d : ℝ) (m : ℤ) (k : ℕ) (hk : 1≤k) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverBrownianBridgePathLaw T)
    let F := crossoverArcBridgeResponse 0 0 d m
    MemLp F (k:ℝ≥0∞) μ ∧ lpNorm F (k:ℝ≥0∞) μ≤Real.exp (T/8*k) :=
  crossoverArc_memLp_and_lpNorm_of_ae_tendsto
    (fun n ↦ memLp_and_lpNorm_crossoverArcBridgeMeshBorder_zero_nat_le hT d n m k hk)
    (Eventually.of_forall (tendsto_det_crossoverArcBridgeMeshBorder_zero d m))

end NHBandPoisson
