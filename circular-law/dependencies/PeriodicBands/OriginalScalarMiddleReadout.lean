module

public import PeriodicBands.ScalarMiddlePanels

/-! # Exact original-law sampling and physical normalization of scalar middle panels -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

theorem scalar_middle_left_continuous (w : ℕ) :
    Continuous (scalarMiddleLeftPanel : (Fin w → Fin (2 * w + 1) → ℂ) → Matrix (Fin w) (Fin w) ℂ) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  by_cases h : i.val ≤ j.val <;> simp only [scalarMiddleLeftPanel, h, dite_true, dite_false] <;> fun_prop

theorem scalar_middle_right_continuous (w : ℕ) :
    Continuous (scalarMiddleRightPanel : (Fin w → Fin (2 * w + 1) → ℂ) → Matrix (Fin w) (Fin w) ℂ) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  by_cases h : j.val ≤ i.val <;> simp only [scalarMiddleRightPanel, h, dite_true, dite_false] <;> fun_prop

theorem scalar_middle_original_square_normalization {w : ℕ} (hw : 0 < w)
    (θ x : Fin w → Fin (2 * w + 1) → ℝ) :
    scalarMiddleSquare (originalRectangularNoise θ x) =
      originalRectangularNoise
        (ambientSquareWeights (2 * w + 1) w (fun i j => θ i (scalarMiddleSquareColumns w i j)))
        (splitRowwiseTestedColumns (scalarMiddleSquareColumns w) x).2 := by
  rw [original_noise_ambient_normalization hw (by omega)]
  rfl

theorem scalar_middle_original_square_weight_bounds {w : ℕ} (hw : 0 < w)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) (θ : Fin w → Fin (2 * w + 1) → ℝ)
    (hθ : ∀ i j, θ i j ∈ Set.Icc ell L) :
    ∀ i j, ambientSquareWeights (2 * w + 1) w (fun i j => θ i (scalarMiddleSquareColumns w i j)) i j ∈
      Set.Icc (ell / Real.sqrt 3) L :=
  ambient_square_weight_bounds (by norm_num : 0 < (3 : ℕ)) hw (by omega) (by omega) (by omega)
    hell hL _ (fun i j => hθ i _)

theorem scalar_middle_original_label_split {F : Type*} (laws : F → RealEntryLaw) {w : ℕ}
    (tags : Fin w → Fin (2 * w + 1) → F) :
    MeasurePreserving (splitRowwiseTestedColumns (scalarMiddleSquareColumns w))
      (Measure.pi (fun i => Measure.pi (fun j => (laws (tags i j)).law)))
      ((Measure.pi (fun i => Measure.pi (fun j =>
        (laws (tags i (untestedColumnEmbedding (scalarMiddleSquareColumns w i) j))).law))).prod
        (Measure.pi (fun i => Measure.pi (fun j => (laws (tags i (scalarMiddleSquareColumns w i j))).law)))) :=
  splitRowwiseTestedColumns_measurePreserving (fun i j => (laws (tags i j)).law) (scalarMiddleSquareColumns w)

theorem scalar_middle_original_panels_ignore_fresh {w : ℕ}
    (θ : Fin w → Fin (2 * w + 1) → ℝ)
    (outside : Fin w → Fin (2 * w + 1 - w) → ℝ) (fresh fresh' : Fin w → Fin w → ℝ) :
    scalarMiddleLeftPanel (originalRectangularNoise θ
      (assembleRowwiseTestedColumns (scalarMiddleSquareColumns w) outside fresh)) =
      scalarMiddleLeftPanel (originalRectangularNoise θ
        (assembleRowwiseTestedColumns (scalarMiddleSquareColumns w) outside fresh')) ∧
    scalarMiddleRightPanel (originalRectangularNoise θ
      (assembleRowwiseTestedColumns (scalarMiddleSquareColumns w) outside fresh)) =
      scalarMiddleRightPanel (originalRectangularNoise θ
        (assembleRowwiseTestedColumns (scalarMiddleSquareColumns w) outside fresh')) := by
  apply scalar_middle_panels_ignore_tested_labels
  intro i k hk
  have h := assembleRowwiseTestedColumns_outside_agreement (scalarMiddleSquareColumns w) outside fresh fresh' i k hk
  simp only [originalRectangularNoise, h]

theorem scalar_middle_original_panels_outside_readout {w : ℕ}
    (θ x : Fin w → Fin (2 * w + 1) → ℝ) :
    scalarMiddleLeftPanel (originalRectangularNoise θ x) =
      scalarMiddleLeftPanel (originalRectangularNoise θ
        (assembleRowwiseTestedColumns (scalarMiddleSquareColumns w)
          (splitRowwiseTestedColumns (scalarMiddleSquareColumns w) x).1 0)) ∧
    scalarMiddleRightPanel (originalRectangularNoise θ x) =
      scalarMiddleRightPanel (originalRectangularNoise θ
        (assembleRowwiseTestedColumns (scalarMiddleSquareColumns w)
          (splitRowwiseTestedColumns (scalarMiddleSquareColumns w) x).1 0)) := by
  have h := scalar_middle_original_panels_ignore_fresh θ
    (splitRowwiseTestedColumns (scalarMiddleSquareColumns w) x).1
    (splitRowwiseTestedColumns (scalarMiddleSquareColumns w) x).2 0
  rw [assembleRowwiseTestedColumns_split] at h
  exact h

theorem scalar_middle_original_outside_panels_measurable {w : ℕ}
    (θ : Fin w → Fin (2 * w + 1) → ℝ) :
    Measurable (fun outside : Fin w → Fin (2 * w + 1 - w) → ℝ =>
      scalarMiddleLeftPanel (originalRectangularNoise θ
        (assembleRowwiseTestedColumns (scalarMiddleSquareColumns w) outside 0))) ∧
    Measurable (fun outside : Fin w → Fin (2 * w + 1 - w) → ℝ =>
      scalarMiddleRightPanel (originalRectangularNoise θ
        (assembleRowwiseTestedColumns (scalarMiddleSquareColumns w) outside 0))) := by
  have hAssembly : Measurable (fun outside : Fin w → Fin (2 * w + 1 - w) → ℝ =>
      assembleRowwiseTestedColumns (scalarMiddleSquareColumns w) outside 0) :=
    (assembleRowwiseTestedColumns_measurable (scalarMiddleSquareColumns w)).comp
      (measurable_id.prodMk measurable_const)
  have hNoise := (originalRectangularNoise_continuous θ).measurable.comp hAssembly
  exact ⟨(scalar_middle_left_continuous w).measurable.comp hNoise,
    (scalar_middle_right_continuous w).measurable.comp hNoise⟩

end PeriodicBands
