module

public import PeriodicBands.UniformRealReference
public import PeriodicBands.OriginalProfileResolvent

/-! # Dimension-independent resolvent concentration for nonsymmetric profiles

The fixed bounded independent reference is an actual Euclidean cube. Its
log-Sobolev constant and the Frobenius input estimate give the required
entrywise mean-deviation and covariance bounds without profile symmetry.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def uniformHermitianMatrix (S : Matrix ι ι ℝ) (e : Fin (Fintype.card (ι × ι)) ≃ ι × ι)
    (D : Matrix ι ι ℂ) (x : Coordinates (Fintype.card (ι × ι))) :=
  hermitization (uniformProfileLinear S e x + D)

theorem uniformHermitianMatrix_contDiff (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ)
    (e : Fin (Fintype.card (ι × ι)) ≃ ι × ι) : ContDiff ℝ 1 (uniformHermitianMatrix S e D) := by
  simpa only [uniformHermitianMatrix, Function.comp_def] using!
    (hermitizationLinear (ι := ι)).toContinuousLinearMap.contDiff.comp (uniform_profile_contDiff S D e 1)

theorem uniformHermitianMatrix_input_energy (S : Matrix ι ι ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (D : Matrix ι ι ℂ) (e : Fin (Fintype.card (ι × ι)) ≃ ι × ι)
    {ε : ℝ} (hMax : ∀ i j, S i j ≤ ε) (x v : Coordinates (Fintype.card (ι × ι))) :
    matrixFrobeniusSq (fderiv ℝ (uniformHermitianMatrix S e D) x v) ≤ 2 * ε * ‖v‖ ^ 2 := by
  let L := (uniformProfileLinear S e).toContinuousLinearMap
  let HL := (hermitizationLinear (ι := ι)).toContinuousLinearMap
  have hd := HL.hasFDerivAt.comp x (L.hasFDerivAt.add (hasFDerivAt_const D x))
  have he : fderiv ℝ (uniformHermitianMatrix S e D) x v = hermitization (L v) := by
    simpa only [uniformHermitianMatrix, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply, add_zero, HL, L] using!
      congrArg (fun T => T v) hd.fderiv
  rw [he, hermitization_frobeniusSq]
  exact (mul_le_mul_of_nonneg_left (uniform_profile_energy_bound S hS e hMax v)
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

theorem uniformProfileLinear_add_mean (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ)
    (e : Fin (Fintype.card (ι × ι)) ≃ ι × ι) (x : Coordinates (Fintype.card (ι × ι))) :
    uniformProfileLinear S e x + D = varianceProfileMatrix S D (uniformOriginalLabels e x) := by
  ext i j
  simp only [uniformProfileLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply,
    varianceProfileMatrix, Matrix.zero_apply, add_zero]

theorem uniform_resolvent_realization (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ)
    (e : Fin (Fintype.card (ι × ι)) ≃ ι × ι) (ξ : ℂ) (x : Coordinates (Fintype.card (ι × ι))) :
    hermitianResolvent (uniformHermitianMatrix S e D x) ξ =
      originalProfileResolvent S D ξ (uniformOriginalLabels e x) := by
  rw [uniformHermitianMatrix, uniformProfileLinear_add_mean]
  rfl

theorem uniform_original_resolvent_meanDeviation
    (S : Matrix ι ι ℝ) (hS : ∀ i j, 0 ≤ S i j) (D : Matrix ι ι ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) (hMax : ∀ i j, S i j ≤ ε)
    {ξ : ℂ} (hξ : 0 < ξ.im) (a b : ι ⊕ ι) :
    (∫ x, ‖originalProfileResolvent S D ξ x a b -
      expectedOriginalProfileResolvent (fun _ => uniformRealEntryLaw) S D ξ a b‖
      ∂originalFlatEntryMeasure (fun _ => uniformRealEntryLaw)) ≤
      2 * resolventConcentrationConstant 48 * Real.sqrt (2 * ε / ξ.im ^ 4) := by
  let e : Fin (Fintype.card (ι × ι)) ≃ ι × ι := (Fintype.equivFin _).symm
  let H := uniformHermitianMatrix S e D
  have hHerm (x) : (H x).IsHermitian := hermitization_isHermitian _
  have h := resolvent_entry_meanDeviation (standardizedCube (Fintype.card (ι × ι)))
    (uniformCube_norm_le _ sqrt_three_pos.le) (standardizedCube_logSobolev _)
    H (uniformHermitianMatrix_contDiff S D e) hHerm hξ a b (by norm_num : (0 : ℝ) ≤ 2) hε
    (uniformHermitianMatrix_input_energy S hS D e hMax)
  have hMP := uniformOriginalLabels_measurePreserving e
  have hRc := originalProfileResolvent_continuous S D hξ.ne'
  have hEntry : Measurable (fun x => originalProfileResolvent S D ξ x a b) :=
    ((matrixEntryCLM a b).continuous.comp hRc).measurable
  have hMean := integral_comp_measurePreserving hMP hEntry.aestronglyMeasurable
  change (∫ x, originalProfileResolvent S D ξ (uniformOriginalLabels e x) a b ∂standardizedCube _) = _ at hMean
  have hDev := integral_comp_measurePreserving hMP
    ((hEntry.sub measurable_const).norm.aestronglyMeasurable)
    (g := fun x => ‖originalProfileResolvent S D ξ x a b -
      expectedOriginalProfileResolvent (fun _ => uniformRealEntryLaw) S D ξ a b‖)
  simp_rw [H, uniform_resolvent_realization] at h
  rw [hMean, ← expectedOriginalProfileResolvent_apply (fun _ => uniformRealEntryLaw) S D hξ a b] at h
  rw [hDev] at h
  exact h

end PeriodicBands
