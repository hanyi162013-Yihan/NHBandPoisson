module

public import PeriodicBands.AllSupportColumnDistances
public import PeriodicBands.SparseDistanceFailureBudget
public import PeriodicBands.OriginalOrthogonalRowBound

/-! # Polynomial sparse-image separation without a net

The original distance bound is unioned over coordinate supports. The
inverse-Gram image estimate then controls every vector in each support,
including all smaller supports, at the a/(2*sqrt(w)) scale.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem sparse_image_lower_bound_mono {w k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : EuclideanSpace ℂ (Fin w) →L[ℂ] F) {γ γ' : ℝ} (hγ : γ' ≤ γ)
    (h : SparseImageLowerBound T k γ) : SparseImageLowerBound T k γ' := by
  intro S hS x hx
  exact (mul_le_mul_of_nonneg_right hγ (norm_nonneg _)).trans (h S hS x hx)

theorem sparse_distance_image_scale {w m k : ℕ} (hw : 0 < w) (hk : k + 1 ≤ w)
    (hGap : (w : ℝ) / 2 ≤ (m - k : ℕ)) {a : ℝ} (ha : 0 < a) :
    a / (2 * Real.sqrt w) ≤
      a * Real.sqrt (((m - k : ℕ) : ℝ) / w) / Real.sqrt (k + 1 : ℕ) := by
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hr : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hRootW : 0 < Real.sqrt (w : ℝ) := Real.sqrt_pos.mpr hwR
  have hRootR : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hr
  have hFrac : (1 / 4 : ℝ) ≤ ((m - k : ℕ) : ℝ) / w := by
    apply (le_div_iff₀ hwR).mpr
    linarith
  have hRoot : (1 / 2 : ℝ) ≤ Real.sqrt (((m - k : ℕ) : ℝ) / w) := by
    have h := Real.sqrt_le_sqrt hFrac
    norm_num at h ⊢
    exact h
  calc
    a / (2 * Real.sqrt w) = (a / 2) / Real.sqrt w := by ring
    _ ≤ (a * Real.sqrt (((m - k : ℕ) : ℝ) / w)) / Real.sqrt w := by
      apply div_le_div_of_nonneg_right _ hRootW.le
      nlinarith
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hRootR
      (Real.sqrt_le_sqrt (by exact_mod_cast hk))

theorem finite_family_original_polynomial_sparse_image {F : Type*} [Fintype F] [Nonempty F]
    (laws : F → RealEntryLaw) {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ w : ℕ in atTop, ∀ m : ℕ, w - 1 ≤ m →
      ∀ tags : Fin m → Fin w → F, ∀ θ : Fin m → Fin w → ℝ,
        (∀ i j, θ i j ∈ Set.Icc ell L) → ∀ D : Matrix (Fin m) (Fin w) ℂ,
      (Measure.pi (fun i : Fin m => Measure.pi (fun j => (laws (tags i j)).law))).real
        {x | ¬SparseImageLowerBound
          ((physicalOriginalMatrix (w : ℝ) θ D x).toEuclideanLin.toContinuousLinearMap)
          (sparseMinorDimension w) (a / (2 * Real.sqrt w))} ≤
        3 * Real.exp (-(a / 4) * w) := by
  obtain ⟨a, ha, hSmall⟩ := finite_family_original_orthogonal_row_bound laws hell hL
  refine ⟨a, ha, ?_⟩
  have hRatioSmall := sparseMinorDimension_ratio_tendsto_zero.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [sparse_distance_failure_exponential ha, hRatioSmall, eventually_ge_atTop (4 : ℕ)]
    with w hBudget hRatio hw
  intro m hm tags θ hθ D
  let k := sparseMinorDimension w - 1
  have hwPos : 0 < w := by omega
  have hwR : (0 : ℝ) < w := by exact_mod_cast hwPos
  have hSD := sparseMinorDimension_bounds hwPos
  have hkEq : k + 1 = sparseMinorDimension w := by dsimp only [k]; omega
  have hkw : k + 1 ≤ w := by omega
  have hDimSmall : 2 * sparseMinorDimension w ≤ w := by
    have hR := (div_lt_iff₀ hwR).mp hRatio
    have hReal : (2 : ℝ) * sparseMinorDimension w ≤ w := by linarith
    exact_mod_cast hReal
  have hkm : k < m := by omega
  have hGap : (w : ℝ) / 2 ≤ (m - k : ℕ) := by
    have hNat : w ≤ 2 * (m - k) := by omega
    have hReal : (w : ℝ) ≤ 2 * (m - k : ℕ) := by exact_mod_cast hNat
    linarith
  let ν := Measure.pi (fun i : Fin m => Measure.pi (fun j => (laws (tags i j)).law))
  have hSub : {x : Fin m → Fin w → ℝ | ¬SparseImageLowerBound
      ((physicalOriginalMatrix (w : ℝ) θ D x).toEuclideanLin.toContinuousLinearMap)
      (sparseMinorDimension w) (a / (2 * Real.sqrt w))} ⊆
      BadScaledColumnSupports (k := k) (w : ℝ) a θ D := by
    intro x hx
    by_contra hNo
    apply hx
    rw [← hkEq]
    exact sparse_image_lower_bound_mono _ (sparse_distance_image_scale hwPos hkw hGap ha)
      (good_column_supports_sparse_image hkw hkm hwR ha θ D x hNo)
  exact (measureReal_mono (μ := ν) (h₂ := measure_ne_top _ _) hSub).trans
    ((hSmall.all_support_column_failure_probability hwR tags θ hθ D).trans (hBudget m k hm hkEq))

end PeriodicBands
