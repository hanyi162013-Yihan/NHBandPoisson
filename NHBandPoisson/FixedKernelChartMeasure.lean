module

public import NHBandPoisson.FixedKernelJacobian
public import NHBandPoisson.DiagonalDensity

/-! The Gaussian area formula for the fixed-parameter kernel chart. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem measurable_fixedKernelFreeVector (O : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ) :
    Measurable (fixedKernelFreeVector O z i) := by
  let G (d : DeletedSite i → ℂ) := (fixedKernelMinor O z i d)⁻¹
  have hG : Measurable G := measurable_complexMatrixInverse.comp (continuous_fixedKernelMinor O z i).measurable
  apply measurable_pi_iff.mpr
  intro j
  change Measurable (fun d ↦ -(∑ k, G d j k * fixedKernelColumn O i k))
  exact (Finset.measurable_fun_sum _ fun k _ ↦
    (hG.eval_matrix (i := j) (j := k)).mul_const _).neg

theorem measurableSet_fixedKernelGoodDiagonals (O : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ) :
    MeasurableSet (fixedKernelGoodDiagonals O z i) := by
  let S := {d : DeletedSite i → ℂ | (fixedKernelMinor O z i d).det ≠ 0}
  let T := ⋂ j : DeletedSite i, {d : DeletedSite i → ℂ | fixedKernelFreeVector O z i d j ≠ 0}
  have hS : MeasurableSet S := (measurableSet_singleton (0 : ℂ)).compl.preimage
    (continuous_fixedKernelMinor O z i).matrix_det.measurable
  have hT : MeasurableSet T := MeasurableSet.iInter fun j ↦
    (measurableSet_singleton (0 : ℂ)).compl.preimage ((measurable_fixedKernelFreeVector O z i).eval (a := j))
  have he : fixedKernelGoodDiagonals O z i = S ∩ T := by
    ext d
    simp [fixedKernelGoodDiagonals, S, T]
  rw [he]
  exact hS.inter hT

noncomputable def fixedKernelDiagonalDensity (i : Site W ℓ) (d : DeletedSite i → ℂ) : ℝ≥0∞ :=
  ∏ j, entryDensity W (d j)

theorem measurable_fixedKernelDiagonalDensity (i : Site W ℓ) :
    Measurable (fixedKernelDiagonalDensity i) :=
  Finset.measurable_fun_prod _ fun j _ ↦ (measurable_entryDensity W).comp (measurable_pi_apply j)

theorem fixedKernelDiagonalLaw_eq_withDensity (hW : 0 < W) (i : Site W ℓ) :
    Measure.pi (fun _ : DeletedSite i ↦ entryLaw W) =
      volume.withDensity (fixedKernelDiagonalDensity i) := by
  have hf (_ : DeletedSite i) : IsFiniteMeasure ((volume : Measure ℂ).withDensity (entryDensity W)) := by
    rw [← entryLaw_eq_withDensity hW]
    infer_instance
  simp only [entryLaw_eq_withDensity hW]
  exact pi_eq_withDensity_prod (fun _ : DeletedSite i ↦ entryDensity W)
    (fun _ ↦ measurable_entryDensity W) hf

/-- The law of the normalized kernel chart on the regular set, with an
arbitrary measurable mark of the realized diagonal and free coordinates. -/
theorem lintegral_fixedKernelFreeVector_changeOfVariables (hW : 0 < W)
    (O : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ)
    {F : (DeletedSite i → ℂ) × (DeletedSite i → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ d in fixedKernelGoodDiagonals O z i, F (d,fixedKernelFreeVector O z i d)
      ∂Measure.pi (fun _ : DeletedSite i ↦ entryLaw W)) =
      ∫⁻ x in fixedKernelChartDomain O z i,
        ENNReal.ofReal (‖(fixedKernelMinor O z i (fixedKernelDiagonal O z i x)).det‖ ^ 2 /
          (∏ j, ‖x j‖ ^ 2)) *
        (fixedKernelDiagonalDensity i (fixedKernelDiagonal O z i x) * F (fixedKernelDiagonal O z i x,x)) := by
  let V := DeletedSite i → ℂ
  let D := fixedKernelDiagonal O z i
  let K := fixedKernelFreeVector O z i
  let G (d : V) := fixedKernelDiagonalDensity i d * F (d,K d)
  have hG : Measurable (fun d : V ↦ F (d,K d)) :=
    hF.comp (measurable_id.prodMk (measurable_fixedKernelFreeVector O z i))
  rw [fixedKernelDiagonalLaw_eq_withDensity hW i,
    restrict_withDensity (measurableSet_fixedKernelGoodDiagonals O z i),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_fixedKernelDiagonalDensity i) hG]
  change (∫⁻ d in fixedKernelGoodDiagonals O z i, G d) = _
  rw [← image_fixedKernelDiagonal]
  have hd (x : V) (hx : x ∈ fixedKernelChartDomain O z i) :
      HasFDerivWithinAt D (fderiv ℝ D x) (fixedKernelChartDomain O z i) x :=
    ((hasFDerivAt_fixedKernelDiagonal_complex O z i x hx.1).restrictScalars ℝ).differentiableAt.hasFDerivAt.hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (measurableSet_fixedKernelChartDomain O z i)
    hd (injOn_fixedKernelDiagonal O z i) G]
  apply setLIntegral_congr_fun (measurableSet_fixedKernelChartDomain O z i)
  intro x hx
  dsimp only [D]
  rw [fixedKernelDiagonal_abs_det_fderiv O z i x hx.1]
  unfold G K
  rw [fixedKernelFreeVector_fixedKernelDiagonal O z i hx]

end NHBandPoisson
