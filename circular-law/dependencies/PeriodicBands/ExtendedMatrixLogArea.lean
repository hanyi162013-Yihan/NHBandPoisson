module

public import PeriodicBands.MatrixNegativeSingularArea
public import PeriodicBands.OriginalRegularizedMoments

/-! # Discharge C.11's extended square-log hypothesis for actual original matrices

The determinant is monic in the planar parameter for every realization. Thus
every singular value is positive almost everywhere in probability times area,
even if the scalar entry laws have atoms. Extended losses agree with the real
losses there, and the planar square bound needs only expected Frobenius energy.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators ENNReal Matrix.Norms.L2Operator
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7000000

theorem empiricalNegativeLog_reverse_eq_matrix {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) :
    empiricalNegativeLog M (fun j => matrixSingularValues A (M - j - 1)) = matrixNegativeSingularLog A := by
  have hDef : matrixNegativeSingularLog A =
      (∑ i : Fin M, negativeLog (matrixSingularValues A i)) / (M : ℝ) := by
    unfold matrixNegativeSingularLog
    rw [Fintype.card_fin]
  rw [hDef]
  unfold empiricalNegativeLog
  apply congrArg (fun t : ℝ => t / (M : ℝ))
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ i : Fin M, negativeLog (matrixSingularValues A (Fin.rev i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have he : M - i.val - 1 = (Fin.rev i).val := by rw [Fin.val_rev]; omega
      change negativeLog (matrixSingularValues A (M - i.val - 1)) = _
      rw [he]
    _ = _ := by simpa only [Fintype.card_fin, Fin.revPerm_apply] using! Equiv.sum_comp Fin.revPerm (fun i : Fin M => negativeLog (matrixSingularValues A i))
  all_goals rfl

theorem shifted_extended_log_eq_ofReal {M : ℕ} (hM : 0 < M)
    (A : Matrix (Fin M) (Fin M) ℂ) (z : ℂ) (hz : characteristicDeterminant A z ≠ 0) :
    extendedEmpiricalNegativeLog M (fun j => matrixSingularValues (Matrix.scalar (Fin M) z - A) (M - j - 1)) =
      ENNReal.ofReal (matrixNegativeSingularLog (Matrix.scalar (Fin M) z - A)) := by
  have hPos : ∀ j < M, 0 < matrixSingularValues (Matrix.scalar (Fin M) z - A) (M - j - 1) := by
    intro j hj
    exact matrix_singular_pos_of_det_ne_zero _ hz ⟨M - j - 1, by simpa only [Fintype.card_fin] using (show M - j - 1 < M by omega)⟩
  rw [← empiricalNegativeLog_ofReal_eq_extended hM _ hPos, empiricalNegativeLog_reverse_eq_matrix]

theorem random_planar_characteristic_ne_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
    {M : ℕ} (hM : 0 < M) (X : Ω → Matrix (Fin M) (Fin M) ℂ) (hX : Measurable X) (s : Set ℂ) :
    ∀ᵐ p : Ω × ℂ ∂μ.prod (volume.restrict s), characteristicDeterminant (X p.1) p.2 ≠ 0 := by
  haveI : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  have hShift : Measurable (fun p : Ω × ℂ => Matrix.scalar (Fin M) p.2 - X p.1) :=
    ((matrix_scalar_measurable (ι := Fin M)).comp measurable_snd).sub (hX.comp measurable_fst)
  have hDet : Measurable (fun p : Ω × ℂ => characteristicDeterminant (X p.1) p.2) :=
    (continuous_id.matrix_det : Continuous (fun A : Matrix (Fin M) (Fin M) ℂ => A.det)).measurable.comp hShift
  have hNonzero : MeasurableSet {p : Ω × ℂ | characteristicDeterminant (X p.1) p.2 ≠ 0} :=
    (hDet (measurableSet_singleton 0)).compl
  apply (Measure.ae_prod_iff_ae_ae hNonzero).mpr
  exact ae_of_all _ (fun x => ae_restrict_of_ae (ae_characteristicDeterminant_ne_zero (X x)))

theorem random_extended_singular_log_planar_square_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {M : ℕ} (hM : 0 < M) (X : Ω → Matrix (Fin M) (Fin M) ℂ) (hX : Measurable X)
    (hEnergy : Integrable (fun x => matrixFrobeniusSq (X x)) μ)
    (s : Set ℂ) (hs : volume s ≠ ⊤) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s) :
    (∫⁻ p : Ω × ℂ, extendedEmpiricalNegativeLog M
      (fun j => matrixSingularValues (Matrix.scalar (Fin M) p.2 - X p.1) (M - j - 1)) ^ 2
      ∂μ.prod (volume.restrict s)) ≤
      ENNReal.ofReal (4 * (∫ z in s, ‖z‖ ^ 2) + volume.real s *
        (4 * (∫ x, matrixFrobeniusSq (X x) ∂μ) / M) + 4 * Real.pi) := by
  haveI : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  have h := random_matrixNegativeSingularLog_planar_square_bound μ X hX hEnergy s hs hz2
  have hAe := random_planar_characteristic_ne_zero μ hM X hX s
  have he : (fun p : Ω × ℂ => extendedEmpiricalNegativeLog M
      (fun j => matrixSingularValues (Matrix.scalar (Fin M) p.2 - X p.1) (M - j - 1)) ^ 2) =ᵐ[μ.prod (volume.restrict s)]
      (fun p => ENNReal.ofReal (matrixNegativeSingularLog (Matrix.scalar (Fin M) p.2 - X p.1) ^ 2)) := by
    filter_upwards [hAe] with p hp
    rw [shifted_extended_log_eq_ofReal hM (X p.1) p.2 hp,
      ENNReal.ofReal_pow (matrixNegativeSingularLog_nonneg _)]
  rw [lintegral_congr_ae he, ← ofReal_integral_eq_lintegral_ofReal h.1 (ae_of_all _ (fun _ => sq_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  simpa only [Fintype.card_fin] using h.2

theorem original_extended_singular_log_planar_square_bound
    {M : ℕ} (hM : 0 < M) (laws : Fin M × Fin M → RealEntryLaw)
    (S : Matrix (Fin M) (Fin M) ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (s : Set ℂ) (hs : volume s ≠ ⊤) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s) :
    (∫⁻ p : (Fin M × Fin M → ℝ) × ℂ, extendedEmpiricalNegativeLog M
      (fun j => matrixSingularValues (Matrix.scalar (Fin M) p.2 - varianceProfileMatrix S 0 p.1) (M - j - 1)) ^ 2
      ∂(originalFlatEntryMeasure laws).prod (volume.restrict s)) ≤
      ENNReal.ofReal (4 * (∫ z in s, ‖z‖ ^ 2) + volume.real s *
        (4 * (∑ i, ∑ j, S i j) / M) + 4 * Real.pi) := by
  have h := random_extended_singular_log_planar_square_bound (originalFlatEntryMeasure laws) hM
    (varianceProfileMatrix S 0) (varianceProfileMatrix_measurable S 0)
    (original_profile_energy_integrable laws S 0) s hs hz2
  rw [original_profile_noise_energy_mean laws S hS] at h
  exact h

end PeriodicBands
