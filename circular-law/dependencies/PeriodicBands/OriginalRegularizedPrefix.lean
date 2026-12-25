module

public import PeriodicBands.OrderedOriginalVariance
public import PeriodicBands.OriginalRegularizedMoments

/-! # Every fixed-prefix section of the original regularized logarithm is integrable -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

theorem original_ordered_prefix_coordinate_memLp {I : Type*} [Fintype I] {N : ℕ}
    (laws : I → RealEntryLaw) (e : Fin N ≃ I) (k : ℕ) (x : Fin N → ℝ) (p : I) :
    MemLp (fun y => orderedOriginalLabels e (fixedPrefix k x y) p) 2
      (Measure.pi (fun i => (laws (e i)).law)) := by
  unfold orderedOriginalLabels fixedPrefix
  by_cases hp : (e.symm p).val < k
  · simpa only [hp, ite_true] using (memLp_const (x (e.symm p)) :
      MemLp (fun _ : Fin N → ℝ => x (e.symm p)) 2 (Measure.pi (fun i => (laws (e i)).law)))
  · have h := (laws (e (e.symm p))).memLp.comp_measurePreserving
      (measurePreserving_eval (fun i => (laws (e i)).law) (e.symm p))
    simpa only [hp, ite_false, Function.comp_def, id_eq] using h

theorem original_regularized_prefix_energy_integrable
    {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (laws : ι × ι → RealEntryLaw) (e : Fin N ≃ ι × ι)
    (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) (k : ℕ) (x : Fin N → ℝ) :
    Integrable (fun y => matrixFrobeniusSq (varianceProfileMatrix S D
      (orderedOriginalLabels e (fixedPrefix k x y)))) (Measure.pi (fun i => (laws (e i)).law)) := by
  have hEntry (i j : ι) : Integrable (fun y => ‖varianceProfileMatrix S D
      (orderedOriginalLabels e (fixedPrefix k x y)) i j‖ ^ 2) (Measure.pi (fun q => (laws (e q)).law)) := by
    have hLp : MemLp (fun y => ((Real.sqrt (S i j) * orderedOriginalLabels e (fixedPrefix k x y) (i, j) : ℝ) : ℂ))
        2 (Measure.pi (fun q => (laws (e q)).law)) :=
      ((original_ordered_prefix_coordinate_memLp laws e k x (i, j)).const_mul (Real.sqrt (S i j))).ofReal
    have hLp' := hLp.add (memLp_const (D i j))
    have hSq := (memLp_two_iff_integrable_sq_norm hLp'.aestronglyMeasurable).mp hLp'
    change Integrable (fun y => ‖((Real.sqrt (S i j) * orderedOriginalLabels e (fixedPrefix k x y) (i, j) : ℝ) : ℂ) + D i j‖ ^ 2)
      (Measure.pi (fun q => (laws (e q)).law)) at hSq
    exact hSq
  unfold matrixFrobeniusSq
  exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hEntry i j))

theorem original_regularized_fixed_prefix_integrable
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {N : ℕ}
    (laws : ι × ι → RealEntryLaw) (e : Fin N ≃ ι × ι)
    (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) (k : ℕ) (x : Fin N → ℝ) :
    Integrable (fun y => regularizedLogDet (varianceProfileMatrix S D
      (orderedOriginalLabels e (fixedPrefix k x y))) η) (Measure.pi (fun i => (laws (e i)).law)) := by
  have hLabels : Measurable (fun y => orderedOriginalLabels e (fixedPrefix k x y)) :=
    (orderedOriginalLabels_measurePreserving laws e).measurable.comp
      ((fixedPrefix_measurable k).comp (measurable_const.prodMk measurable_id))
  exact integrable_regularizedLogDet _ _ ((varianceProfileMatrix_measurable S D).comp hLabels)
    (original_regularized_prefix_energy_integrable laws e S D k x) hη

theorem original_regularized_profile_two_resampling_lipschitz
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η)
    (p : ι × ι) (x : ι × ι → ℝ) (u v : ℝ) :
    |regularizedLogDet (varianceProfileMatrix S D (Function.update x p u)) η -
      regularizedLogDet (varianceProfileMatrix S D (Function.update x p v)) η| ≤
        (Real.sqrt (S p.1 p.2) / (2 * η * Fintype.card ι)) * |u - v| := by
  have h := regularized_profile_coordinate_resampling S D hη (Function.update x p v) p.1 p.2 u
  simpa only [Prod.mk.eta, Function.update_idem, Function.update_self] using h

end PeriodicBands
