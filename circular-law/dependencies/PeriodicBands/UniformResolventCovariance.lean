module

public import PeriodicBands.UniformResolventConcentration

/-! # Actual reference-resolvent products factorize as maximum variance vanishes -/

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

theorem originalProfileResolvent_product_integrable (laws : ι × ι → RealEntryLaw)
    (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) {ξ : ℂ} (hξ : 0 < ξ.im) (a b c d : ι ⊕ ι) :
    Integrable (fun x => originalProfileResolvent S D ξ x a b * originalProfileResolvent S D ξ x c d)
      (originalFlatEntryMeasure laws) := by
  have hc := originalProfileResolvent_continuous S D hξ.ne'
  have hf := (matrixEntryCLM a b).continuous.comp hc
  have hg := (matrixEntryCLM c d).continuous.comp hc
  apply (integrable_const (1 / ξ.im ^ 2 : ℝ)).mono' (hf.mul hg).aestronglyMeasurable
  apply ae_of_all
  intro x
  change ‖originalProfileResolvent S D ξ x a b * originalProfileResolvent S D ξ x c d‖ ≤ _
  rw [norm_mul]
  exact (mul_le_mul (originalProfileResolvent_entry_norm_le S D hξ x a b)
    (originalProfileResolvent_entry_norm_le S D hξ x c d) (norm_nonneg _) (by positivity)).trans_eq (by ring)

def uniformResolventCovarianceRate (ε : ℝ) (ξ : ℂ) : ℝ :=
  (2 * resolventConcentrationConstant 48 * Real.sqrt (2 * ε / ξ.im ^ 4)) / ξ.im

theorem uniform_original_resolvent_covariance
    (S : Matrix ι ι ℝ) (hS : ∀ i j, 0 ≤ S i j) (D : Matrix ι ι ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) (hMax : ∀ i j, S i j ≤ ε)
    {ξ : ℂ} (hξ : 0 < ξ.im) (a b c d : ι ⊕ ι) :
    ‖(∫ x, originalProfileResolvent S D ξ x a b * originalProfileResolvent S D ξ x c d
        ∂originalFlatEntryMeasure (fun _ => uniformRealEntryLaw)) -
      expectedOriginalProfileResolvent (fun _ => uniformRealEntryLaw) S D ξ a b *
        expectedOriginalProfileResolvent (fun _ => uniformRealEntryLaw) S D ξ c d‖ ≤
      uniformResolventCovarianceRate ε ξ := by
  let laws := fun _ : ι × ι => uniformRealEntryLaw
  have h := complex_covariance_norm_le_meanDeviation (originalFlatEntryMeasure laws)
    (originalProfileResolvent_entry_integrable laws S D hξ a b)
    (originalProfileResolvent_entry_integrable laws S D hξ c d)
    (originalProfileResolvent_product_integrable laws S D hξ a b c d)
    (by positivity : 0 ≤ 1 / ξ.im)
    (ae_of_all _ (fun x => originalProfileResolvent_entry_norm_le S D hξ x c d))
  rw [← expectedOriginalProfileResolvent_apply laws S D hξ a b,
    ← expectedOriginalProfileResolvent_apply laws S D hξ c d] at h
  apply h.trans
  have hb := mul_le_mul_of_nonneg_left
    (uniform_original_resolvent_meanDeviation S hS D hε hMax hξ a b) (by positivity : 0 ≤ 1 / ξ.im)
  simpa only [uniformResolventCovarianceRate, div_eq_mul_inv, mul_comm, mul_one, mul_assoc] using! hb

theorem uniformResolventCovarianceRate_tendsto_zero (ξ : ℂ) :
    Filter.Tendsto (fun ε : ℝ => uniformResolventCovarianceRate ε ξ) (nhds 0) (nhds 0) := by
  have hC : Continuous (fun ε : ℝ => uniformResolventCovarianceRate ε ξ) := by
    unfold uniformResolventCovarianceRate
    fun_prop
  simpa only [uniformResolventCovarianceRate, mul_zero, zero_div, Real.sqrt_zero] using
    hC.continuousAt.tendsto (x := (0 : ℝ))

end PeriodicBands
