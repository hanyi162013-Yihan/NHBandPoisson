module

public import NHBandPoisson.CrossoverPhysicalResponseReindex

/-! The incoming columns of the physical border are the paired
normal columns to which the flat zero-mode estimate applies. -/

@[expose] public noncomputable section

open Filter Matrix
open scoped Topology BigOperators Kronecker Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "P" => F×F
local notation "N" => P⊕P
local notation "U" => ComplexUnitary F
local notation "H" => Matrix P P ℂ
local notation "I[" l "]" => J[l]×P
local notation "A[" l "]" => (J[l]⊕J[l])×P
local notation "X[" l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)

theorem tendsto_crossoverPhysicalIncomingFlatResponse (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (hSize : ∀ n,3≤l n+1) (x : ∀ n,X[l n]) (y : ∀ n,J[l n]→U)
    (a : ℕ→ℂ) {δ B : ℝ} (hδ : 0<δ) (ha : ∀ n,δ≤1-‖a n‖^2) (hB : 0≤B) :
    let U₀ n (i : J[l n]) := crossoverPhysicalCausalTopFrame (ginibreFramePhysicalPrefix (x n) i)
    let V₀ n (i : J[l n]) := crossoverPhysicalCausalBottomFrame (ginibreFramePhysicalPrefix (x n) i) (y n i)
    let V n := (ginibreAugmentedLeftUnitary (ginibreRingSiteFlavorUnitary (y n))).val*crossoverPhysicalRawNormals (x n)
    let F₀ n := ginibreRingGaugedAugmentedFlat (l n) (k+1) (a n)
    let S₀ n := crossoverPhysicalZeroMode (l:=l n) (k:=k) ((1-‖a n‖^2:ℝ):ℂ)
    (∀ᶠ n in atTop,∀ i p q,‖U₀ n i p q‖≤B ∧ ‖V₀ n i p q‖≤B) →
    (∀ m,∀ ε>0,∀ᶠ n in atTop,∀ i j p q,cyclicBlockDistance i j≤m →
      ‖U₀ n j p q-U₀ n i p q‖≤ε ∧ ‖V₀ n j p q-V₀ n i p q‖≤ε) →
    Tendsto (fun n ↦ crossoverRectangularFrobeniusSq ((F₀ n)⁻¹*V n-S₀ n*V n)) atTop (𝓝 0) := by
  intro U₀ V₀ V F₀ S₀ hUV hMod
  have h := tendsto_crossoverFlatPairedNormal_error_sq l hl hSize a hδ ha hB U₀ V₀ hUV hMod
  refine h.congr fun n ↦ ?_
  exact (crossoverRectangularFrobeniusSq_crossoverPhysicalFlatNormalResponse (a n) (x n) (y n)).symm

end NHBandPoisson
