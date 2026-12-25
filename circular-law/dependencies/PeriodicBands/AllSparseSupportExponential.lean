module

public import PeriodicBands.AllColumnSupportMinors
public import PeriodicBands.SparseSupportCount

/-! # Exponentially likely minors simultaneously on every sparse support

The actual number of supports is subexponential; the original-law row
process supplies an exponential gain in the number of surplus rows.
-/

@[expose] public section
noncomputable section
open MeasureTheory Matrix Filter
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem FixedEntryConcentration.original_all_sparse_support_minors_exponential
    {F : Type*} {laws : F → RealEntryLaw} {ell δ p : ℝ}
    (hSmall : FixedEntryConcentration laws ell δ p) (hδ : 0 < δ) (hp : 0 < p) (hp1 : p < 1) :
    ∀ᶠ w : ℕ in atTop, ∀ tags : ℕ → Fin w → F, ∀ θ : ℕ → Fin w → ℝ,
      (∀ n j, ell ≤ θ n j) → ∀ D : ℕ → Fin w → ℂ, ∀ m : ℕ, (w : ℝ) / 2 ≤ m →
      (Measure.pi (fun i : Fin (sparseMinorDimension w + m) =>
        Measure.pi (fun j => (laws (tags i.val j)).law))).real
        {x | ∃ s : ColumnSupport w (sparseMinorDimension w),
          ¬HasLargeRowMinor (δ / ((sparseMinorDimension w : ℝ) * Real.sqrt w))
            (fun i j => ((θ i.val (s.embedding j) * x i (s.embedding j) / Real.sqrt w : ℝ) : ℂ) +
              D i.val (s.embedding j))} ≤
        Real.exp ((greedyExponentialParameter p / (1 - greedyExponentialParameter p * p)) * (p / (1 - p))) *
          Real.exp (-(Real.log (greedyExponentialParameter p) / 4) * w) := by
  let c := Real.log (greedyExponentialParameter p)
  let C := Real.exp ((greedyExponentialParameter p / (1 - greedyExponentialParameter p * p)) * (p / (1 - p)))
  have hc : 0 < c := Real.log_pos (greedyExponentialParameter_bounds hp hp1).1
  have hCount := sparse_support_count_subexponential (show 0 < c / 4 by positivity)
  filter_upwards [hCount, eventually_ge_atTop (1 : ℕ)] with w hCount hw
  intro tags θ hθ D m hm
  have hAll := hSmall.original_all_support_minors_bound hδ hp hp1 (sparseMinorDimension_bounds hw).1
    hw tags θ hθ D m
  apply hAll.trans
  have hC : 0 ≤ C := (Real.exp_pos _).le
  calc
    _ ≤ Real.exp ((c / 4) * w) * (C * Real.exp (-c * m)) :=
      mul_le_mul_of_nonneg_right hCount (by positivity)
    _ = C * Real.exp ((c / 4) * w - c * m) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    _ ≤ C * Real.exp (-(c / 4) * w) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
      nlinarith

theorem FixedEntryConcentration.original_all_sparse_support_determinant_cutoff
    {F : Type*} {laws : F → RealEntryLaw} {ell δ p : ℝ}
    (hSmall : FixedEntryConcentration laws ell δ p) (hδ : 0 < δ) (hp : 0 < p) (hp1 : p < 1) :
    ∀ᶠ w : ℕ in atTop, ∀ tags : ℕ → Fin w → F, ∀ θ : ℕ → Fin w → ℝ,
      (∀ n j, ell ≤ θ n j) → ∀ D : ℕ → Fin w → ℂ, ∀ m : ℕ, (w : ℝ) / 2 ≤ m →
      (Measure.pi (fun i : Fin (sparseMinorDimension w + m) =>
        Measure.pi (fun j => (laws (tags i.val j)).law))).real
        {x | ∃ s : ColumnSupport w (sparseMinorDimension w),
          ¬∃ r : Fin (sparseMinorDimension w) → Fin (sparseMinorDimension w + m),
            Function.Injective r ∧ Real.exp (-((|Real.log δ| + 2) * w)) ≤
              ‖Matrix.det (fun i j => ((θ (r i).val (s.embedding j) * x (r i) (s.embedding j) /
                Real.sqrt w : ℝ) : ℂ) + D (r i).val (s.embedding j))‖} ≤
        Real.exp ((greedyExponentialParameter p / (1 - greedyExponentialParameter p * p)) * (p / (1 - p))) *
          Real.exp (-(Real.log (greedyExponentialParameter p) / 4) * w) := by
  filter_upwards [hSmall.original_all_sparse_support_minors_exponential hδ hp hp1,
    eventually_ge_atTop (1 : ℕ)] with w hAll hw
  intro tags θ hθ D m hm
  apply (measureReal_mono (h₂ := measure_ne_top _ _) ?_).trans (hAll tags θ hθ D m hm)
  rintro x ⟨s, hs⟩
  refine ⟨s, ?_⟩
  rintro ⟨r, hr, hDet⟩
  exact hs ⟨r, hr, (sparseMinorDimension_exponential_cutoff hδ hw).trans hDet⟩

end PeriodicBands
