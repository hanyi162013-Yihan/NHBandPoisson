module

public import PeriodicBands.OriginalSquareNoiseCutoff
public import PeriodicBands.PhysicalPastHistory

/-! # Exact flattening of the original independent row array -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem independent_rows_uncurry_measurePreserving {ι κ Ω : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace Ω] (μ : ι × κ → Measure Ω) [∀ p, SigmaFinite (μ p)] :
    MeasurePreserving (Function.uncurry : (ι → κ → Ω) → (ι × κ → Ω))
      (Measure.pi (fun i => Measure.pi (fun j => μ (i, j)))) (Measure.pi μ) := by
  have hMeas : Measurable (Function.uncurry : (ι → κ → Ω) → (ι × κ → Ω)) :=
    Measurable.of_eval (fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1))
  refine ⟨hMeas, (Measure.pi_eq (fun s hs => ?_)).symm⟩
  rw [Measure.map_apply hMeas (MeasurableSet.univ_pi hs)]
  have hSet : Function.uncurry ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i : ι => Set.univ.pi (fun j : κ => s (i, j))) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, Function.uncurry_apply_pair]
    exact ⟨fun h i j => h (i, j), fun h p => h p.1 p.2⟩
  rw [hSet, Measure.pi_pi, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  exact Measure.pi_pi _ _

theorem original_row_array_noise_energy_cutoff {F : Type*} [Fintype F]
    (laws : F → RealEntryLaw) {w : ℕ} (hw : 0 < w) (tags : ℕ → Fin w → F)
    (θ : ℕ → Fin w → ℝ) {B : ℝ} (hB : 0 ≤ B) (hθ : ∀ i j, θ i j ^ 2 ≤ B) :
    (Measure.pi (fun i : Fin w => Measure.pi (fun j => (laws (tags i.val j)).law))).real
      {x | (B + 2) * w < ∑ i, ∑ j, ‖physicalPastNoise w θ x i j‖ ^ 2} ≤
        noiseEnergyFailureBudget laws B w := by
  let tags' : Fin w × Fin w → F := fun p => tags p.1.val p.2
  let θ' : Fin w × Fin w → ℝ := fun p => θ p.1.val p.2
  let E : Set ((Fin w × Fin w) → ℝ) :=
    {ξ | (B + 2) * w < squaredFrobeniusEnergy (scaledOriginalNoise w θ' ξ)}
  have hE : MeasurableSet E := by
    have hEnergy : Continuous (fun ξ => squaredFrobeniusEnergy (scaledOriginalNoise w θ' ξ)) := by
      unfold squaredFrobeniusEnergy scaledOriginalNoise
      fun_prop
    exact measurableSet_lt measurable_const hEnergy.measurable
  have hMP := independent_rows_uncurry_measurePreserving (fun p : Fin w × Fin w => (laws (tags' p)).law)
  have hEq := congrArg ENNReal.toReal (hMP.measure_preimage hE.nullMeasurableSet)
  have hEvent : {x : Fin w → Fin w → ℝ | (B + 2) * w < ∑ i, ∑ j, ‖physicalPastNoise w θ x i j‖ ^ 2} =
      Function.uncurry ⁻¹' E := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, squaredFrobeniusEnergy, scaledOriginalNoise,
      physicalPastNoise, Fin.isLt, dite_true, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      tags', θ', Function.uncurry_apply_pair]
  rw [hEvent, show (Measure.pi (fun i : Fin w => Measure.pi (fun j => (laws (tags i.val j)).law))).real
    (Function.uncurry ⁻¹' E) = (Measure.pi (fun p => (laws (tags' p)).law)).real E from hEq]
  exact original_square_noise_energy_cutoff laws hw tags' θ' hB (fun p => hθ p.1.val p.2)

end PeriodicBands
