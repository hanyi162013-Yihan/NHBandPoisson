module

public import PeriodicBands.ComplexAnnealedPositiveExcess

/-! # A small annealed mean gap gives absolute potential error with an area/M remainder -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw EllipticLaw.Section4
open scoped BigOperators ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

theorem complex_profile_annealed_absolute_gap_bound {M : ℕ} (hM : 0 < M)
    (laws : Fin M → Fin M → CenteredUnitLaw) (S : Matrix (Fin M) (Fin M) ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hDiag : ∀ i, 0 < S i i)
    {V : ℝ} (hRows : ∀ i, ∑ j, S i j ≤ V)
    (s : Set ℂ) (hFinite : volume s ≠ ∞) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s)
    {R : ℝ} (hzR : ∀ z ∈ s, ‖z‖ ≤ R) :
    let μ := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
    let H := fun z => complexProfileAnnealedLogDet laws S z / M
    let X := fun q : (Fin M → Fin M → ℂ) × ℂ => normalizedLogDet (randomMatrix S q.1) q.2
    Integrable (fun q => |H q.2 - X q|) (μ.prod (volume.restrict s)) ∧
      (∫ q, |H q.2 - X q| ∂μ.prod (volume.restrict s)) ≤
        (∫ q, H q.2 - X q ∂μ.prod (volume.restrict s)) + volume.real s / M := by
  letI : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  let μ := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
  let σ := (volume : Measure ℂ).restrict s
  letI : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hFinite⟩
  let H := fun z => complexProfileAnnealedLogDet laws S z / M
  let X := fun q : (Fin M → Fin M → ℂ) × ℂ => normalizedLogDet (randomMatrix S q.1) q.2
  have hFi : Integrable H σ := (complex_profile_annealed_log_det_integrableOn laws S hDiag s hzR).div_const M
  have hHi : Integrable (fun q : (Fin M → Fin M → ℂ) × ℂ => H q.2) (μ.prod σ) :=
    (measurePreserving_snd : MeasurePreserving Prod.snd (μ.prod σ) σ).integrable_comp_of_integrable hFi
  have hXi : Integrable X (μ.prod σ) :=
    (complex_profile_potential_joint_L2 μ laws S hS hRows id (MeasurePreserving.id μ) s hFinite hz2).1
  have hUp := complex_profile_annealed_positive_excess hM laws S hDiag s hFinite
  have hPoint (q : (Fin M → Fin M → ℂ) × ℂ) :
      |H q.2 - X q| = (H q.2 - X q) + 2 * max 0 (X q - H q.2) := by
    by_cases h : 0 ≤ H q.2 - X q
    · rw [abs_of_nonneg h, max_eq_left (by linarith : X q - H q.2 ≤ 0)]
      ring
    · have h' := le_of_not_ge h
      rw [abs_of_nonpos h', max_eq_right (by linarith : 0 ≤ X q - H q.2)]
      ring
  refine ⟨(hHi.sub hXi).abs, ?_⟩
  have hEq := integral_congr_ae (μ := μ.prod σ) (ae_of_all _ hPoint)
  rw [integral_add (f := fun q => H q.2 - X q) (g := fun q => 2 * max 0 (X q - H q.2))
    (hHi.sub hXi) (hUp.1.const_mul 2), integral_const_mul] at hEq
  rw [hEq]
  have hCost : 2 * (volume.real s / (2 * (M : ℝ))) = volume.real s / M := by ring
  have hScaled := mul_le_mul_of_nonneg_left hUp.2 (by norm_num : (0 : ℝ) ≤ 2)
  rw [hCost] at hScaled
  linarith only [hScaled]

end PeriodicBands
