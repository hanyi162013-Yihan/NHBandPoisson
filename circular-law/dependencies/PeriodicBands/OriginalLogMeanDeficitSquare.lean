module

public import PeriodicBands.DenseSquareLogMean
public import PeriodicBands.OriginalRelativeDeformedSquare
public import PeriodicBands.ConditionalDeterminantTail

/-! # The actual relative-square bound expressed around a common log-second-moment center -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter
open scoped Topology Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

theorem original_square_common_center_upper_loss {w : ℕ} (hw : 0 < w)
    (laws : Fin w → Fin w → RealEntryLaw) (θ : Fin w → Fin w → ℝ)
    {ell U : ℝ} (hell : 0 < ell) (hU : 0 < U) (hθ : ∀ i j, θ i j ∈ Set.Icc ell U)
    (D : Matrix (Fin w) (Fin w) ℂ) :
    let μ := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
    let f := fun x => ‖(originalRectangularNoise θ x + D).det‖ ^ 2
    Integrable (fun x => relativePositiveLogEnergy (f x) (denseSquareMeanEnergy θ D)) μ ∧
      (∫ x, relativePositiveLogEnergy (f x) (denseSquareMeanEnergy θ D) ∂μ) ≤ 1 / 2 := by
  have h := original_square_upper_log_loss hw laws θ hell hU hθ D
  dsimp only at h
  rw [dense_square_mean_energy_actual laws θ D] at h
  exact h

theorem original_square_mean_deficit_measurableSet {Ω : Type*} [MeasurableSpace Ω] {w : ℕ}
    (θ : Fin w → Fin w → ℝ) (D : Ω → Matrix (Fin w) (Fin w) ℂ) (hD : Measurable D) (k ε : ℝ) :
    MeasurableSet {q : Ω × (Fin w → Fin w → ℝ) |
      ¬IsUnit (originalRectangularNoise θ q.2 + D q.1) ∨
        k + ε * graphLogVolume (D q.1) <
          denseSquareLogMean θ (D q.1) - Real.log ‖(originalRectangularNoise θ q.2 + D q.1).det‖} := by
  have hA : Measurable (fun q : Ω × (Fin w → Fin w → ℝ) => originalRectangularNoise θ q.2 + D q.1) :=
    ((originalRectangularNoise_continuous θ).measurable.comp measurable_snd).add (hD.comp measurable_fst)
  have hDet := continuous_id.matrix_det.measurable.comp hA
  have hMean : Measurable (fun q : Ω × (Fin w → Fin w → ℝ) => denseSquareLogMean θ (D q.1)) :=
    (dense_square_log_mean_measurable θ).comp (hD.comp measurable_fst)
  have hCost : Measurable (fun q : Ω × (Fin w → Fin w → ℝ) => k + ε * graphLogVolume (D q.1)) :=
    measurable_const.add (measurable_const.mul (graphLogVolume_measurable.comp (hD.comp measurable_fst)))
  exact (hA matrix_isUnit_measurableSet).compl.union
    (measurableSet_lt hCost (hMean.sub (Real.measurable_log.comp hDet.norm)))

theorem finite_family_original_log_mean_deficit_square
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → RealEntryLaw)
    {ell U : ℝ} (hell : 0 < ell) (hU : 0 < U) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ w : ℕ in atTop,
      ∀ tags : Fin w → Fin w → F, ∀ θ : Fin w → Fin w → ℝ,
      (∀ i j, θ i j ∈ Set.Icc ell U) → ∀ D : Matrix (Fin w) (Fin w) ℂ,
      (Measure.pi (fun i => Measure.pi (fun j => (laws (tags i j)).law))).real
        {x | ¬IsUnit (originalRectangularNoise θ x + D) ∨
          C * w + C * (1 + Real.log w) / w * graphLogVolume D <
            denseSquareLogMean θ D - Real.log ‖(originalRectangularNoise θ x + D).det‖} ≤
        min 1 (C / Real.sqrt w) := by
  obtain ⟨C₀, hC₀, hRelative⟩ := finite_family_original_relative_deformed_square laws hell hU
  let K := denseMomentWeightCost ell U / 2
  have hK : 0 ≤ K := by dsimp only [K, denseMomentWeightCost]; positivity
  let C := C₀ + K + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  have hCC₀ : C₀ ≤ C := by dsimp only [C]; linarith
  have hCost : C₀ + K ≤ C := by dsimp only [C]; linarith
  refine ⟨C, hC, ?_⟩
  filter_upwards [hRelative, eventually_ge_atTop 1] with w hRelative hw1
  intro tags θ hθ D
  have hw : 0 < w := by omega
  let μ := Measure.pi (fun i => Measure.pi (fun j => (laws (tags i j)).law))
  have hLog : 0 ≤ Real.log (w : ℝ) := Real.log_nonneg (by exact_mod_cast hw1)
  have hRatio : 0 ≤ (1 + Real.log (w : ℝ)) / w := div_nonneg (by linarith) (Nat.cast_nonneg w)
  have hScale : C₀ * (1 + Real.log w) / w * graphLogVolume D ≤
      C * (1 + Real.log w) / w * graphLogVolume D := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC₀ hRatio) (graphLogVolume_nonneg D)
    convert h using 1 <;> ring
  have hMeanUpper : denseSquareLogMean θ D ≤ graphLogVolume D + K * w := by
    have h := (abs_le.mp (dense_square_log_mean_graph_bound hw θ hell hU hθ D)).2
    dsimp only [K]
    linarith
  have hCostW := mul_le_mul_of_nonneg_right hCost (Nat.cast_nonneg w : (0 : ℝ) ≤ w)
  have hSub : {x | ¬IsUnit (originalRectangularNoise θ x + D) ∨
        C * w + C * (1 + Real.log w) / w * graphLogVolume D <
          denseSquareLogMean θ D - Real.log ‖(originalRectangularNoise θ x + D).det‖} ⊆
      {x | ¬IsUnit (originalRectangularNoise θ x + D) ∨
        Real.log ‖(originalRectangularNoise θ x + D).det‖ <
          (1 - C₀ * (1 + Real.log w) / w) * graphLogVolume D - C₀ * w} := by
    intro x hx
    rcases hx with hUnit | hDeficit
    · exact Or.inl hUnit
    · right
      nlinarith
  apply (measureReal_mono (μ := μ) (h₂ := measure_ne_top _ _) hSub).trans
  exact (hRelative tags θ hθ D).trans
    (min_le_min le_rfl (div_le_div_of_nonneg_right hCC₀ (Real.sqrt_nonneg _)))

end PeriodicBands
