module

public import PeriodicBands.ConditionalWeakDeformedFloor
public import PeriodicBands.ConditionalIntermediateSingular
public import PeriodicBands.InverseGraphVolumeQuantileBudget

/-! # Actual original-law inverse volume under an independent arbitrary deformation

The explicit bound separates the bottom `q` singular values from the
remaining quantiles. Choosing `q` proportional to `log(w)` gives the
inverse-volume estimate used in the relative square theorem, before its
residual deformation and pivot are assembled.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Matrix
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

def weakFloorThreshold {w : ℕ} (δ : ℝ) (D : Matrix (Fin w) (Fin w) ℂ) : ℝ :=
  δ / ((w : ℝ) ^ 2 * Real.sqrt w * (1 + ‖D‖ + (w : ℝ) ^ 2) ^ 2)

def weakFloorInverseVolumeBudget {w : ℕ} (δ c : ℝ) (q : ℕ)
    (D : Matrix (Fin w) (Fin w) ℂ) : ℝ :=
  (q : ℝ) * Real.log (1 + 1 / weakFloorThreshold δ D) +
    (w : ℝ) * (1 + Real.log (1 + 2 / c))

theorem finite_family_original_weak_inverse_volume_with_outside
    {F Ω : Type*} [Fintype F] [Nonempty F] [MeasurableSpace Ω]
    (laws : F → RealEntryLaw) {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) :
    ∃ δ K c : ℝ, 0 < δ ∧ 0 < K ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ q : ℕ, 2 ≤ q → ∀ tags : Fin (n + 1) → Fin (n + 1) → F,
      ∀ θ : Fin (n + 1) → Fin (n + 1) → ℝ, (∀ i j, θ i j ∈ Set.Icc ell L) →
      ∀ μ : Measure Ω, ∀ _hμ : IsProbabilityMeasure μ,
      ∀ D : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, Measurable D →
      (μ.prod (Measure.pi (fun i : Fin (n + 1) => Measure.pi (fun j => (laws (tags i j)).law)))).real
        {z | ¬IsUnit (originalRectangularNoise θ z.2 + D z.1) ∨
          weakFloorInverseVolumeBudget δ c q (D z.1) <
            graphLogVolume (originalRectangularNoise θ z.2 + D z.1)⁻¹} ≤
        min 1 (K / Real.sqrt (n + 1 : ℕ) +
          3 * (((n + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-c * q)) := by
  obtain ⟨δ, K, hδ, hK, hFloor⟩ :=
    finite_family_original_weak_deformed_floor_with_outside (Ω := Ω) laws hell hL
  obtain ⟨c, hc, hQuantile⟩ :=
    finite_family_original_simultaneous_quantiles_with_outside (Ω := Ω) laws hell hL
  refine ⟨δ, K, c, hδ, hK, hc, ?_⟩
  filter_upwards [hFloor, eventually_ge_atTop 3] with n hFloor hn
  intro q hq tags θ hθ μ hμ D hD
  letI : IsProbabilityMeasure μ := hμ
  let w := n + 1
  let ν := μ.prod (Measure.pi (fun i : Fin w => Measure.pi (fun j => (laws (tags i j)).law)))
  let A := fun z : Ω × (Fin w → Fin w → ℝ) => originalRectangularNoise θ z.2 + D z.1
  let BadFloor := {z : Ω × (Fin w → Fin w → ℝ) |
    matrixSingularValues (A z) n < weakFloorThreshold δ (D z.1)}
  let BadQuantile := {z : Ω × (Fin w → Fin w → ℝ) | ∃ j : Fin w, q ≤ j.val ∧
    matrixSingularValues (A z) (w - j.val - 1) < c * j.val / w}
  have hFloorProb : ν.real BadFloor ≤ min 1 (K / Real.sqrt (n + 1 : ℕ)) :=
    hFloor tags θ hθ μ hμ D hD
  have hQuantileProb : ν.real BadQuantile ≤ min 1 (3 * (w : ℝ) ^ 2 * Real.exp (-c * q)) :=
    hQuantile w q (by dsimp only [w]; omega) hq tags θ hθ μ hμ D hD
  have hSub : {z : Ω × (Fin w → Fin w → ℝ) | ¬IsUnit (A z) ∨
      weakFloorInverseVolumeBudget δ c q (D z.1) < graphLogVolume (A z)⁻¹} ⊆ BadFloor ∪ BadQuantile := by
    intro z hz
    by_contra hNo
    have hNoFloor : z ∉ BadFloor := fun h => hNo (Or.inl h)
    have hNoQuantile : z ∉ BadQuantile := fun h => hNo (Or.inr h)
    have hw : 0 < w := by dsimp only [w]; omega
    have hwR : (0 : ℝ) < w := Nat.cast_pos.mpr hw
    have hPos : 0 < weakFloorThreshold δ (D z.1) := by unfold weakFloorThreshold; positivity
    have hLower : weakFloorThreshold δ (D z.1) ≤ matrixSingularValues (A z) (w - 1) := by
      have hIndex : w - 1 = n := by dsimp only [w]; omega
      rw [hIndex]
      exact le_of_not_gt hNoFloor
    have hUnit := isUnit_of_least_singular_lower hw (A z) hPos hLower
    have hAll : ∀ j : Fin w, q ≤ j.val → c * j.val / w ≤
        matrixSingularValues (A z) (w - j.val - 1) := by
      intro j hj
      exact le_of_not_gt (fun h => hNoQuantile ⟨j, hj, h⟩)
    have hVolume := inverse_graph_volume_from_floor_and_quantiles hw (by omega : 1 ≤ q)
      (A z) hPos hc hLower hAll
    rcases hz with hSingular | hLarge
    · exact hSingular hUnit
    · exact (not_lt_of_ge hVolume) hLarge
  apply le_min (measureReal_le_one (μ := ν))
  apply (measureReal_mono (μ := ν) (h₂ := measure_ne_top _ _) hSub).trans
  apply (measureReal_union_le _ _).trans
  exact add_le_add (hFloorProb.trans (min_le_right _ _)) (hQuantileProb.trans (min_le_right _ _))

end PeriodicBands
