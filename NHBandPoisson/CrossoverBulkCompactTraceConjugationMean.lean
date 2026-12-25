module

public import NHBandPoisson.CrossoverBulkCompactTraceConjugation
public import NHBandPoisson.CrossoverBulkCompactTraceLimit

/-! A slowly varying unitary conjugator preserves every fixed-lag
mean limit of the compact quadratic term. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped Topology Matrix.Norms.L2Operator Fin.CommRing Fin.IntCast

namespace NHBandPoisson

variable {k : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "G" => ComplexUnitary (Fin (k+1))

theorem integrable_and_integral_norm_crossoverBulkCompactTraceLag_siteConjugate_sub_le
    {l : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u : Ω→J[l]→G) (Y : Ω→J[l]→M) (hu : Measurable u) (hY : Measurable Y)
    (e : Ω→ℝ) (he : ∀ z,0≤e z)
    (hStep : ∀ z i,‖(u z (finRotate (l+1) i)).val-(u z i).val‖≤e z)
    (hI : Integrable (fun z ↦ e z*∑ i,‖Y z i‖^2) μ) (j : ℤ) :
    let Z (z : Ω) (i : J[l]) := (u z i).val*Y z i*(u z i).valᴴ
    let F (z : Ω) := crossoverBulkCompactTraceLag (Z z) (Int.cast j)-
      crossoverBulkCompactTraceLag (Y z) (Int.cast j)
    Integrable F μ ∧
      (∫ z,‖F z‖ ∂μ)≤(2*(k+1:ℝ)*(j.natAbs:ℝ))*(∫ z,e z*∑ i,‖Y z i‖^2 ∂μ) := by
  intro Z F
  let C := 2*(k+1:ℝ)*(j.natAbs:ℝ)
  have hZ (i : J[l]) : Measurable (fun z ↦ Z z i) := by
    have hU : Measurable (fun z ↦ (u z i).val) :=
      continuous_subtype_val.measurable.comp ((measurable_pi_apply i).comp hu)
    exact (hU.mul ((measurable_pi_apply i).comp hY)).mul
      (continuous_id.matrix_conjTranspose.measurable.comp hU)
  have hM {U : Ω→J[l]→M} (hU : ∀ i,Measurable (fun z ↦ U z i)) :
      Measurable (fun z ↦ crossoverBulkCompactTraceLag (U z) (Int.cast j)) :=
    Finset.measurable_sum _ fun i _ ↦ continuous_id.matrix_trace.measurable.comp
      ((hU i).mul (hU (i+Int.cast j)))
  have hF : Measurable F := (hM hZ).sub (hM fun i ↦ (measurable_pi_apply i).comp hY)
  have hBound (z : Ω) : ‖F z‖≤C*(e z*∑ i,‖Y z i‖^2) :=
    (norm_sub_crossoverBulkCompactTraceLag_siteConjugate_int_le (u z) (Y z) (he z) (hStep z) j).trans_eq
      (by unfold C; ring)
  have hIF : Integrable F μ := (hI.const_mul C).mono' hF.aestronglyMeasurable (.of_forall hBound)
  refine ⟨hIF,(integral_mono hIF.norm (hI.const_mul C) hBound).trans_eq ?_⟩
  rw [integral_const_mul]

set_option maxHeartbeats 4500000 in
theorem tendsto_integral_norm_crossoverBulkCompactTraceLag_siteConjugate
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (μ : ∀ n,Measure (Ω n))
    (l : ℕ→ℕ) (u : ∀ n,Ω n→J[l n]→G) (Y : ∀ n,Ω n→J[l n]→M)
    (hu : ∀ n,Measurable (u n)) (hY : ∀ n,Measurable (Y n))
    (e : ∀ n,Ω n→ℝ) (he : ∀ n z,0≤e n z)
    (hStep : ∀ n z i,‖(u n z (finRotate (l n+1) i)).val-(u n z i).val‖≤e n z)
    (hI : ∀ᶠ n in atTop,Integrable (fun z ↦ e n z*∑ i,‖Y n z i‖^2) (μ n))
    (hMom : Tendsto (fun n ↦ ∫ z,e n z*∑ i,‖Y n z i‖^2 ∂μ n) atTop (𝓝 0))
    (j : ℤ) :
    let Z (n : ℕ) (z : Ω n) (i : J[l n]) := (u n z i).val*Y n z i*(u n z i).valᴴ
    (∀ᶠ n in atTop,Integrable (fun z ↦ crossoverBulkCompactTraceLag (Z n z) (Int.cast j)-
      crossoverBulkCompactTraceLag (Y n z) (Int.cast j)) (μ n)) ∧
    Tendsto (fun n ↦ ∫ z,‖crossoverBulkCompactTraceLag (Z n z) (Int.cast j)-
      crossoverBulkCompactTraceLag (Y n z) (Int.cast j)‖ ∂μ n) atTop (𝓝 0) := by
  intro Z
  have h := hI.mono fun n hn ↦
    integrable_and_integral_norm_crossoverBulkCompactTraceLag_siteConjugate_sub_le (μ n)
      (u n) (Y n) (hu n) (hY n) (e n) (he n) (hStep n) hn j
  exact ⟨h.mono (fun _ hn ↦ hn.1),squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (h.mono fun _ hn ↦ hn.2) (by simpa only [mul_zero] using hMom.const_mul (2*(k+1:ℝ)*(j.natAbs:ℝ)))⟩

end NHBandPoisson
