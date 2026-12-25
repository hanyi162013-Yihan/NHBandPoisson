module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # The actual independent Gaussian boundary panels give independent standard Gaussian row groups -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

def standardGaussianRawRowLaw (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d => gaussianReal 0 1)

instance standardGaussianRawRowLaw_probability (d : ℕ) : IsProbabilityMeasure (standardGaussianRawRowLaw d) := by
  unfold standardGaussianRawRowLaw
  infer_instance

def boundaryPanelRowReadout {d m r : ℕ} (e : Fin d ≃ (Fin m ⊕ Fin r))
    (p : (Fin m → Fin d → ℝ) × (Fin r → Fin d → ℝ)) : Fin d → Fin d → ℝ :=
  fun i => Sum.elim p.1 p.2 (e i)

def boundaryGaussianGroupReadout {d m r : ℕ} (e : Fin d ≃ (Fin m ⊕ Fin r))
    (p : (Fin m → Fin d → ℝ) × (Fin r → Fin d → ℝ)) : Fin d → EuclideanSpace ℝ (Fin d) :=
  fun i => WithLp.toLp 2 (boundaryPanelRowReadout e p i)

theorem boundary_panel_row_readout_measurePreserving {d m r : ℕ}
    (e : Fin d ≃ (Fin m ⊕ Fin r)) :
    MeasurePreserving (boundaryPanelRowReadout e)
      ((Measure.pi (fun _ : Fin m => standardGaussianRawRowLaw d)).prod
        (Measure.pi (fun _ : Fin r => standardGaussianRawRowLaw d)))
      (Measure.pi (fun _ : Fin d => standardGaussianRawRowLaw d)) := by
  have hJoin := measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Fin m ⊕ Fin r => standardGaussianRawRowLaw d)
  have hReindex := measurePreserving_piCongrLeft (fun _ : Fin d => standardGaussianRawRowLaw d) e.symm
  have h := hReindex.comp hJoin
  convert h using 1
  funext p i
  have hAt := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin d => Fin d → ℝ) e.symm
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin r => Fin d → ℝ)).symm p) (e i)
  rw [e.symm_apply_apply] at hAt
  change Sum.elim p.1 p.2 (e i) =
    (MeasurableEquiv.piCongrLeft (fun _ : Fin d => Fin d → ℝ) e.symm
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin r => Fin d → ℝ)).symm p)) i
  rw [hAt]
  cases e i <;> rfl

theorem boundary_gaussian_group_readout_measurePreserving {d m r : ℕ}
    (e : Fin d ≃ (Fin m ⊕ Fin r)) :
    MeasurePreserving (boundaryGaussianGroupReadout e)
      ((Measure.pi (fun _ : Fin m => standardGaussianRawRowLaw d)).prod
        (Measure.pi (fun _ : Fin r => standardGaussianRawRowLaw d)))
      (Measure.pi (fun _ : Fin d => stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  have hRow : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
      (standardGaussianRawRowLaw d) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have hRows := measurePreserving_pi (fun _ : Fin d => standardGaussianRawRowLaw d)
    (fun _ : Fin d => stdGaussian (EuclideanSpace ℝ (Fin d))) (fun _ => hRow)
  have h := hRows.comp (boundary_panel_row_readout_measurePreserving e)
  convert h using 1
  rfl

end PeriodicBands
