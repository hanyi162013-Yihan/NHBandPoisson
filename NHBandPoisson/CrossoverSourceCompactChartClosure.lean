module

public import NHBandPoisson.CrossoverCompactChartDecodedPath
public import NHBandPoisson.GinibreCyclicChartClosure
public import NHBandPoisson.GinibreSpectralBridgeGaugedMaximum
public import NHBandPoisson.CrossoverCompactBridgeGridInterpolationError

/-! The actual decoded increments inherit exact closure on the regular
heat chart and therefore give a cyclic site-frame product. -/

@[expose] public noncomputable section

open Matrix Set
open scoped Matrix.Norms.Operator ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "," l "]" => (Fin (l + 1) × (Fin k × Fin k) → ℝ)

theorem exists_crossoverSourceCompactChart_closure (k : ℕ) {qMax : ℝ}
    (hqMax₀ : 0 ≤ qMax) (hqMax : qMax < 1) :
    ∃ δ > (0 : ℝ), ∀ (l : ℕ) (q : ℝ), q ∈ Icc (0 : ℝ) qMax →
      let p := (finRotate (l + 1)).symm
      let a := ginibreAngularIncrementWeight q
      let T := ginibreCyclicCoordinateTransfer (k := k) p a (1 - a)
      ∀ (X : V[k,l]), (∀ i, ‖ginibreCyclicCoordinateMatrix X i‖ ≤ δ) →
      ∀ (ζ : G[k] → M[k]) (x : Fin (l + 1) → G[k]),
      (∀ i, (ζ (x i)).IsHermitian) →
      (∀ i, ginibreMatrixExponential (Complex.I • ζ (x i)) = (x i).val) →
      T X = ginibreCyclicCoordinateEncode (ζ ∘ x) →
      ginibreOrderedFinProduct x = 1 →
      ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements X) = 1 := by
  obtain ⟨δ, hδ, hT⟩ := exists_ginibreCyclicCoordinateTransfer_central_closure k hqMax₀ hqMax
  refine ⟨δ, hδ, ?_⟩
  intro l q hq p a T X hX ζ x hHerm hExp hTr hClosed
  let φ (u : G[k]) : ℝ≥0∞ := if u = 1 then 1 else 0
  have hφ (u v : G[k]) : φ (u * v * u⁻¹) = φ v := by
    have hv : u * v * u⁻¹ = 1 ↔ v = 1 := by
      constructor
      · intro h
        exact (show v = u⁻¹ * (u * v * u⁻¹) * u by group).trans (by rw [h]; simp)
      · intro h
        simp [h]
    simp only [φ, hv]
  have hX' : X ∈ ginibreCyclicTransferDomain (k := k) (J := Fin (l + 1)) δ := hX
  have h := hT l q hq X hX' φ hφ
  have hx : ginibreProductExponential (T X) = x := by
    rw [hTr]
    funext i
    apply Subtype.ext
    change ginibreMatrixExponential
      (Complex.I • ginibreCyclicCoordinateMatrix (ginibreCyclicCoordinateEncode (ζ ∘ x)) i) = (x i).val
    rw [ginibreCyclicCoordinateMatrix_encode (ζ ∘ x) hHerm, Function.comp_apply]
    exact hExp i
  change φ (ginibreOrderedFinProduct (ginibreProductExponential (T X))) =
    φ (ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements X)) at h
  rw [hx, hClosed] at h
  by_contra hn
  simp [φ, hn] at h

theorem crossoverSourceCompact_cyclicPrefix_step {G : Type*} [Group G] {l : ℕ}
    (γ : Fin (l + 1) → G) (hγ : ginibreOrderedFinProduct γ = 1) (i : Fin (l + 1)) :
    let U (i : Fin (l + 1)) := ginibreGroupIntervalProduct γ 0 i.val
    U (finRotate (l + 1) i) = U i * γ i := by
  intro U
  have hStep := ginibreGroupIntervalProduct_add_adjacent γ (Nat.zero_le i.val)
    (Nat.le_succ i.val) (Nat.succ_le_of_lt i.isLt)
  rw [ginibreGroupIntervalProduct_single γ i] at hStep
  change ginibreGroupIntervalProduct γ 0 (finRotate (l + 1) i).val = U i * γ i
  rw [hStep]
  by_cases hi : i = Fin.last l
  · subst i
    rw [finRotate_last]
    have hEnd : ginibreGroupIntervalProduct γ 0 (l+1) = ginibreOrderedFinProduct γ := by
      rw [ginibreGroupIntervalProduct_prefix γ (le_rfl : l+1 ≤ l+1)]
      congr 1
    rw [show (0 : Fin (l + 1)).val = 0 by rfl, show (Fin.last l).val = l by rfl, hEnd, hγ]
    simp [ginibreGroupIntervalProduct, ginibreOrderedFinProduct]
  · rw [coe_finRotate_of_ne_last hi]

end NHBandPoisson
