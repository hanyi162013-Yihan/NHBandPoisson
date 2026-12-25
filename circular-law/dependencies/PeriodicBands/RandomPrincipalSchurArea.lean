module

public import PeriodicBands.PrincipalSchurArea
public import PeriodicBands.MatrixNegativeSingularArea
public import EllipticLaw.Appendix.NonnegativeFiberBounds

/-! # Random principal Schur deformations have an integrated graph cost linear in outside energy -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw
open scoped BigOperators ENNReal Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem principal_schur_deformation_composition_measurable {Ω : Type*} [MeasurableSpace Ω]
    {w m : ℕ} (hw : 0 < w) (hm : 0 < m)
    (B : Ω → Matrix (Fin w) (Fin m) ℂ) (C : Ω → Matrix (Fin m) (Fin w) ℂ)
    (E : Ω → Matrix (Fin m) (Fin m) ℂ) (z : Ω → ℂ)
    (hB : Measurable B) (hC : Measurable C) (hE : Measurable E) (hz : Measurable z) :
    Measurable (fun q => principalSchurDeformation (B q) (C q) (E q) (z q)) := by
  letI : Nonempty (Fin w) := Fin.pos_iff_nonempty.mp hw
  letI : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hShift : Measurable (fun q => E q - Matrix.scalar (Fin m) (z q)) :=
    hE.sub ((matrix_scalar_measurable (ι := Fin m)).comp hz)
  have hInv := matrix_actual_inverse_measurable.comp hShift
  have hFirst := rectangular_matrix_mul_measurable B (fun q => (E q - Matrix.scalar (Fin m) (z q))⁻¹) hB hInv
  have hLast := rectangular_matrix_mul_measurable _ C hFirst hC
  exact (((matrix_scalar_measurable (ι := Fin w)).comp hz).neg).sub hLast

theorem random_principal_schur_graph_area {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {w m : ℕ} (hw : 0 < w) (hm : 0 < m) (hWM : w ≤ m)
    (B : Ω → Matrix (Fin w) (Fin m) ℂ) (C : Ω → Matrix (Fin m) (Fin w) ℂ)
    (E : Ω → Matrix (Fin m) (Fin m) ℂ) (hB : Measurable B) (hC : Measurable C) (hE : Measurable E)
    (hBF : Integrable (fun q => matrixFrobeniusSq (B q)) μ)
    (hCF : Integrable (fun q => matrixFrobeniusSq (C q)) μ)
    (hEF : Integrable (fun q => matrixFrobeniusSq (E q)) μ)
    (s : Set ℂ) (hs : volume s ≠ ∞) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s) :
    Integrable (fun q : Ω × ℂ => graphLogVolume (principalSchurDeformation (B q.1) (C q.1) (E q.1) q.2))
      (μ.prod (volume.restrict s)) ∧
      (∫ q : Ω × ℂ, graphLogVolume (principalSchurDeformation (B q.1) (C q.1) (E q.1) q.2)
        ∂μ.prod (volume.restrict s)) ≤
      volume.real s * (∫ q, matrixFrobeniusSq (B q) / 2 + matrixFrobeniusSq (C q) / 2 +
        matrixFrobeniusSq (E q) + (w : ℝ) * Real.log 2 ∂μ) +
      ((w : ℝ) / 2 + m) * (∫ z in s, ‖z‖ ^ 2) +
      (m : ℝ) * Real.sqrt (2 * Real.pi * volume.real s) := by
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hs⟩
  let ν := (volume : Measure ℂ).restrict s
  let F := fun q : Ω × ℂ => graphLogVolume (principalSchurDeformation (B q.1) (C q.1) (E q.1) q.2)
  let K := fun q => matrixFrobeniusSq (B q) / 2 + matrixFrobeniusSq (C q) / 2 + matrixFrobeniusSq (E q) + (w : ℝ) * Real.log 2
  let T := ((w : ℝ) / 2 + m) * (∫ z in s, ‖z‖ ^ 2) + (m : ℝ) * Real.sqrt (2 * Real.pi * volume.real s)
  let b := fun q => volume.real s * K q + T
  have hD := principal_schur_deformation_composition_measurable hw hm
    (fun q : Ω × ℂ => B q.1) (fun q => C q.1) (fun q => E q.1) Prod.snd
    (hB.comp measurable_fst) (hC.comp measurable_fst) (hE.comp measurable_fst) measurable_snd
  have hF : Measurable F := graphLogVolume_measurable.comp hD
  have hK : Integrable K μ := (((hBF.div_const 2).add (hCF.div_const 2)).add hEF).add (integrable_const _)
  have hb : Integrable b μ := (hK.const_mul (volume.real s)).add (integrable_const T)
  have hFib : ∀ᵐ q ∂μ, Integrable (fun z => F (q, z)) ν ∧ (∫ z, F (q, z) ∂ν) ≤ b q := by
    apply ae_of_all
    intro q
    have h := principal_schur_graph_area_bound hm hWM (B q) (C q) (E q) s hs hz2
    refine ⟨h.1, ?_⟩
    dsimp only [b, K, T]
    linarith [h.2]
  have h := integrable_nonnegative_prod_of_integrable_fiber_bound μ ν hF
    (fun q => graphLogVolume_nonneg _) b hb hFib
  have hIntegral : (∫ q, b q ∂μ) = volume.real s * (∫ q, K q ∂μ) + T := by
    change (∫ q, volume.real s * K q + T ∂μ) = _
    rw [integral_add (hK.const_mul (volume.real s)) (integrable_const T), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  refine ⟨h.1, ?_⟩
  have hBound := h.2
  rw [hIntegral] at hBound
  dsimp only [K, T] at hBound
  nlinarith

end PeriodicBands
