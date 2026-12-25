module

public import PeriodicBands.OriginalRegularizedMoments
public import EllipticLaw.Appendix.ExpectedHermitianResolvent
public import EllipticLaw.Appendix.ResolventCovariance

/-! # Actual Hermitized resolvents for arbitrary independent real entry laws -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def originalProfileResolvent (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) (ξ : ℂ)
    (x : ι × ι → ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  hermitianResolvent (hermitization (varianceProfileMatrix S D x)) ξ

def expectedOriginalProfileResolvent (laws : ι × ι → RealEntryLaw)
    (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) (ξ : ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  expectedHermitianResolvent (originalFlatEntryMeasure laws)
    (fun x => hermitization (varianceProfileMatrix S D x)) ξ

theorem original_profile_hermitization_continuous (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) :
    Continuous (fun x : ι × ι → ℝ => hermitization (varianceProfileMatrix S D x)) := by
  apply hermitizationLinear.toContinuousLinearMap.continuous.comp
  have h : Continuous (varianceProfileMatrix S D) := by
    unfold varianceProfileMatrix
    fun_prop
  exact h

theorem originalProfileResolvent_continuous (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ)
    {ξ : ℂ} (hξ : ξ.im ≠ 0) : Continuous (originalProfileResolvent S D ξ) :=
  continuous_hermitianResolvent_of_continuous _ (original_profile_hermitization_continuous S D)
    (fun x => hermitization_isHermitian _) hξ

theorem originalProfileResolvent_norm_le (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ)
    {ξ : ℂ} (hξ : 0 < ξ.im) (x : ι × ι → ℝ) :
    ‖originalProfileResolvent S D ξ x‖ ≤ 1 / ξ.im :=
  hermitianResolvent_norm_le _ (hermitization_isHermitian _) hξ

theorem originalProfileResolvent_entry_norm_le (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ)
    {ξ : ℂ} (hξ : 0 < ξ.im) (x : ι × ι → ℝ) (a b : ι ⊕ ι) :
    ‖originalProfileResolvent S D ξ x a b‖ ≤ 1 / ξ.im :=
  hermitianResolvent_entry_bound _ (hermitization_isHermitian _) hξ a b

theorem originalProfileResolvent_integrable (laws : ι × ι → RealEntryLaw)
    (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) {ξ : ℂ} (hξ : 0 < ξ.im) :
    Integrable (originalProfileResolvent S D ξ) (originalFlatEntryMeasure laws) :=
  integrable_hermitianResolvent _ _ (original_profile_hermitization_continuous S D)
    (fun _ => hermitization_isHermitian _) hξ

theorem originalProfileResolvent_entry_integrable (laws : ι × ι → RealEntryLaw)
    (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) {ξ : ℂ} (hξ : 0 < ξ.im) (a b : ι ⊕ ι) :
    Integrable (fun x => originalProfileResolvent S D ξ x a b) (originalFlatEntryMeasure laws) :=
  (matrixEntryCLM a b).integrable_comp (originalProfileResolvent_integrable laws S D hξ)

theorem expectedOriginalProfileResolvent_apply (laws : ι × ι → RealEntryLaw)
    (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) {ξ : ℂ} (hξ : 0 < ξ.im) (a b : ι ⊕ ι) :
    expectedOriginalProfileResolvent laws S D ξ a b =
      ∫ x, originalProfileResolvent S D ξ x a b ∂originalFlatEntryMeasure laws :=
  expectedHermitianResolvent_apply _ _ (original_profile_hermitization_continuous S D)
    (fun _ => hermitization_isHermitian _) hξ a b

theorem expectedOriginalProfileResolvent_norm_le (laws : ι × ι → RealEntryLaw)
    (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) {ξ : ℂ} (hξ : 0 < ξ.im) :
    ‖expectedOriginalProfileResolvent laws S D ξ‖ ≤ 1 / ξ.im :=
  expectedHermitianResolvent_norm_le _ _ (fun _ => hermitization_isHermitian _) hξ

end PeriodicBands
