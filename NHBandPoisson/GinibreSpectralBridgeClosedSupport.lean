module

public import NHBandPoisson.GinibreSpectralHeatBridge

/-! The normalized heat bridge is supported on arrays of increments
whose ordered product is exactly the identity. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

@[simp] theorem ginibreOrderedFinProduct_closedIncrements {G : Type*} [Group G]
    {n : ℕ} (x : Fin n → G) :
    ginibreOrderedFinProduct (ginibreClosedIncrements x)=1 := by
  rw [ginibreClosedIncrements,ginibreOrderedFinProduct_snoc,mul_inv_cancel]

theorem ae_ginibreNormalizedClosedBridge_product_one {G : Type*} [Group G]
    [MeasurableSpace G] [MeasurableSingletonClass G] [MeasurableMul₂ G] [MeasurableInv G]
    (μ : Measure G) (p : ℝ → G → ℝ≥0∞) (t : ℝ) (n : ℕ) :
    ∀ᵐ x ∂ginibreNormalizedClosedBridge μ p t n, ginibreOrderedFinProduct x=1 := by
  let P := @ginibreOrderedFinProduct G _ (n+1)
  let c := @ginibreClosedIncrements G _ n
  let A : Set (Fin (n+1) → G) := {x | P x≠1}
  have hA : MeasurableSet A := ((measurable_ginibreOrderedFinProduct (n+1))
    (measurableSet_singleton (1:G))).compl
  have hPre : c ⁻¹' A=∅ := by
    ext x
    simp [A,P,c]
  rw [ae_iff]
  change ginibreNormalizedClosedBridge μ p t n A=0
  unfold ginibreNormalizedClosedBridge
  rw [Measure.smul_apply,Measure.map_apply (measurable_ginibreClosedIncrements n) hA]
  change _ • ((Measure.pi (fun _ : Fin n ↦ μ)).withDensity (ginibreClosedBridgeWeight p t))
    (c ⁻¹' A)=0
  rw [hPre,measure_empty,smul_zero]

theorem ae_ginibreSpectralHeatBridge_product_one (k : ℕ) (t : ℝ) (n : ℕ) :
    ∀ᵐ x ∂ginibreSpectralHeatBridge k t n, ginibreOrderedFinProduct x=1 :=
  ae_ginibreNormalizedClosedBridge_product_one (complexUnitaryHaar (Fin k))
    (ginibreSpectralHeatKernel k) t n

end NHBandPoisson
