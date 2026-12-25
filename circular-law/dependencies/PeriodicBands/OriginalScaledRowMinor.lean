module

public import PeriodicBands.ConditionalLargeRowMinor
public import PeriodicBands.SparseMinorDimension

/-! # The quantitative minor bound at the paper's physical noise scale -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem HasLargeRowMinor.physical_scale {n k : ℕ} {δ w : ℝ} (hw : 0 < w)
    (θ : Fin n → Fin k → ℝ) (D : Matrix (Fin n) (Fin k) ℂ) (x : Fin n → Fin k → ℝ)
    (h : HasLargeRowMinor (δ / k)
      (fun i j => ((θ i j * x i j : ℝ) : ℂ) + (Real.sqrt w : ℂ) * D i j)) :
    HasLargeRowMinor (δ / ((k : ℝ) * Real.sqrt w))
      (fun i j => ((θ i j * x i j / Real.sqrt w : ℝ) : ℂ) + D i j) := by
  have h' := h.sqrt_scaled hw
  rw [div_div] at h'
  convert h' using 1
  ext i j
  have hSqrt : Real.sqrt w ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
  have hSqrtC : (Real.sqrt w : ℂ) ≠ 0 := by exact_mod_cast hSqrt
  change ((θ i j * x i j / Real.sqrt w : ℝ) : ℂ) + D i j =
    (((Real.sqrt w)⁻¹ : ℝ) : ℂ) * (((θ i j * x i j : ℝ) : ℂ) + (Real.sqrt w : ℂ) * D i j)
  push_cast
  field_simp [hSqrtC]
  <;> ring

theorem FixedEntryConcentration.original_scaled_row_minor_exponential
    {F : Type*} {laws : F → RealEntryLaw} {ell δ p : ℝ}
    (hSmall : FixedEntryConcentration laws ell δ p) (hδ : 0 < δ) (hp : 0 < p) (hp1 : p < 1)
    {k : ℕ} (hk : 0 < k) (tags : ℕ → Fin k → F)
    (θ : ℕ → Fin k → ℝ) (hθ : ∀ n j, ell ≤ θ n j) (D : ℕ → Fin k → ℂ) (m : ℕ)
    {w : ℝ} (hw : 0 < w) :
    (Measure.pi (fun i : Fin (k + m) => Measure.pi (fun j => (laws (tags i.val j)).law))).real
      {x | ¬HasLargeRowMinor (δ / ((k : ℝ) * Real.sqrt w))
        (fun i j => ((θ i.val j * x i j / Real.sqrt w : ℝ) : ℂ) + D i.val j)} ≤
      Real.exp ((greedyExponentialParameter p / (1 - greedyExponentialParameter p * p)) * (p / (1 - p))) *
        Real.exp (-Real.log (greedyExponentialParameter p) * m) := by
  apply (measureReal_mono (h₂ := measure_ne_top _ _) ?_).trans
    (hSmall.original_large_row_minor_exponential hδ hp hp1 hk tags θ hθ
      (fun n j => (Real.sqrt w : ℂ) * D n j) m)
  intro x hx hMinor
  exact hx (hMinor.physical_scale hw (fun i => θ i.val) (fun i => D i.val) x)

end PeriodicBands
