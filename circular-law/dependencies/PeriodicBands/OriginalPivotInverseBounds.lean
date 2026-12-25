module

public import PeriodicBands.OriginalSimultaneousQuantiles
public import PeriodicBands.FiniteFamilyLeastSingular
public import PeriodicBands.LeastSingularInverseNorm
public import PeriodicBands.MatrixInverseSingularQuantiles

/-! # Joint actual inverse and inverse-quantile success for an original pivot -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem square_inverse_quantile_upper_of_lower {w : ℕ} (A : Matrix (Fin w) (Fin w) ℂ)
    (hA : IsUnit A) (j : Fin w) (hj : 0 < j.val) {c : ℝ} (hc : 0 < c)
    (hLower : c * j.val / w ≤ matrixSingularValues A (w - j.val - 1)) :
    matrixSingularValues A⁻¹ j ≤ (w : ℝ) / (c * j.val) := by
  have hw : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  have hjR : (0 : ℝ) < j.val := by exact_mod_cast hj
  have h := matrix_inverse_singular_quantile_upper A hA
    ⟨j.val, by simpa only [Fintype.card_fin] using j.isLt⟩ (div_pos (mul_pos hc hjR) hw)
    (by simpa only [Fintype.card_fin] using hLower)
  have hEq : 1 / (c * j.val / w) = (w : ℝ) / (c * j.val) := by field_simp
  simpa only [hEq] using h

theorem finite_family_original_pivot_inverse_bounds
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → RealEntryLaw)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) (A : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ q₀ : ℕ, 2 ≤ q₀ → ∀ tags : Fin (n + 1) → Fin (n + 1) → F,
      ∀ θ : Fin (n + 1) → Fin (n + 1) → ℝ, (∀ i j, θ i j ∈ Set.Icc ell L) →
      ∀ D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, ‖D‖ ≤ ((n + 1 : ℕ) : ℝ) ^ A →
      (Measure.pi (fun i : Fin (n + 1) => Measure.pi (fun j => (laws (tags i j)).law))).real
        {x | ¬IsUnit (originalRectangularNoise θ x + D) ∨
          ((n + 1 : ℕ) : ℝ) ^ (2 * A + 8) < ‖(originalRectangularNoise θ x + D)⁻¹‖ ∨
          ∃ j : Fin (n + 1), q₀ ≤ j.val ∧
            ((n + 1 : ℕ) : ℝ) / (c * j.val) <
              matrixSingularValues (originalRectangularNoise θ x + D)⁻¹ j} ≤
        min 1 (K * (1 + Real.log ((n + 1 : ℕ) : ℝ)) *
            Real.sqrt ((1 + Real.log ((n + 1 : ℕ) : ℝ)) / (n + 1 : ℕ)) +
          3 * (((n + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-c * q₀)) := by
  obtain ⟨c, hc, hQuant⟩ := finite_family_original_simultaneous_quantiles laws hell hL
  obtain ⟨K, hK, hLeast⟩ := finite_family_original_least_singular_nat_polynomial laws hell hL A
  refine ⟨c, K, hc, hK, ?_⟩
  filter_upwards [hLeast, eventually_ge_atTop 3] with n hLeast hn
  intro q₀ hq₀ tags θ hθ D hD
  let w := n + 1
  let T := fun x : Fin (n + 1) → Fin (n + 1) → ℝ => originalRectangularNoise θ x + D
  let ν := Measure.pi (fun i : Fin (n + 1) => Measure.pi (fun j => (laws (tags i j)).law))
  let BadLeast := {x | matrixSingularValues (T x) n < 1 / (w : ℝ) ^ (2 * A + 8)}
  let BadQuant := {x | ∃ j : Fin (n + 1), q₀ ≤ j.val ∧
    matrixSingularValues (T x) (w - j.val - 1) < c * j.val / w}
  have hw : 0 < w := by dsimp only [w]; omega
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hSub : {x | ¬IsUnit (T x) ∨ (w : ℝ) ^ (2 * A + 8) < ‖(T x)⁻¹‖ ∨
      ∃ j : Fin (n + 1), q₀ ≤ j.val ∧ (w : ℝ) / (c * j.val) < matrixSingularValues (T x)⁻¹ j} ⊆
      BadLeast ∪ BadQuant := by
    intro x hx
    by_contra hNot
    have hNotLeast : x ∉ BadLeast := fun h => hNot (Or.inl h)
    have hNotQuant : x ∉ BadQuant := fun h => hNot (Or.inr h)
    have hLower : 1 / (w : ℝ) ^ (2 * A + 8) ≤ matrixSingularValues (T x) (w - 1) := by
      simpa only [BadLeast, Set.mem_ofPred_eq, w, Nat.add_sub_cancel] using le_of_not_gt hNotLeast
    have ht : 0 < 1 / (w : ℝ) ^ (2 * A + 8) := by positivity
    have hUnit := isUnit_of_least_singular_lower hw (T x) ht hLower
    have hInv := inverse_operator_norm_of_least_singular_lower hw (T x) ht hLower
    simp only [one_div_one_div] at hInv
    rcases hx with hx | hx | ⟨j, hj, hx⟩
    · exact hx hUnit
    · exact not_lt_of_ge hInv hx
    · have hjPos : 0 < j.val := by omega
      have hOriginal : c * j.val / w ≤ matrixSingularValues (T x) (w - j.val - 1) := by
        by_contra h
        exact hNotQuant ⟨j, hj, lt_of_not_ge h⟩
      exact not_lt_of_ge (square_inverse_quantile_upper_of_lower (T x) hUnit j hjPos hc hOriginal) hx
  apply le_min (measureReal_le_one (μ := ν))
  apply (measureReal_mono (μ := ν) (h₂ := measure_ne_top _ _) hSub).trans
  apply (measureReal_union_le BadLeast BadQuant).trans
  exact add_le_add ((hLeast tags θ hθ D hD).trans (min_le_right _ _))
    ((hQuant w q₀ (by dsimp only [w]; omega) hq₀ tags θ hθ D).trans (min_le_right _ _))

end PeriodicBands
