module

public import NHBandPoisson.SchurFlagSupportLaw
public import NHBandPoisson.DiagonalDensity

/-! Product Gaussian density in the Schur pivot and free coordinates. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "E" => SchurFlagChartCoordinates k m

variable (S : (Fin k ⊕ Fin m) → (Fin k ⊕ Fin m) → Prop) [DecidableRel S]
variable (q : SchurFlagSupportedPivots (k := k) S)

def schurFlagSplitLaw (W : ℕ) : Measure (E × SchurFlagFreeRows S q) :=
  (Measure.pi (fun _ : SchurFlagChartIndex k m ↦ entryLaw W)).prod
    (Measure.pi (fun r : R ↦ Measure.pi (fun _ : SchurFlagFreeLabel S q r ↦ entryLaw W)))

def schurFlagSplitDensity (W : ℕ) (x : E × SchurFlagFreeRows S q) : ℝ≥0∞ :=
  (∏ i, entryDensity W (x.1 i)) * ∏ r : R, ∏ j : SchurFlagFreeLabel S q r, entryDensity W (x.2 r j)

theorem measurable_schurFlagSplitDensity (W : ℕ) :
    Measurable (schurFlagSplitDensity S q W) := by
  apply Measurable.mul
  · exact Finset.measurable_fun_prod _ (fun i _ ↦
      (measurable_entryDensity W).comp ((measurable_pi_apply i).comp measurable_fst))
  · exact Finset.measurable_fun_prod _ (fun r _ ↦ Finset.measurable_fun_prod _ (fun j _ ↦
      (measurable_entryDensity W).comp ((measurable_pi_apply j).comp
        ((measurable_pi_apply r).comp measurable_snd))))

theorem schurFlagSplitLaw_eq_withDensity {W : ℕ} (hW : 0 < W) :
    schurFlagSplitLaw S q W = volume.withDensity (schurFlagSplitDensity S q W) := by
  have hpi (I : Type) [Fintype I] : (Measure.pi (fun _ : I ↦ entryLaw W)) =
      (volume : Measure (I → ℂ)).withDensity (fun u ↦ ∏ i, entryDensity W (u i)) := by
    simp only [entryLaw_eq_withDensity hW]
    exact pi_eq_withDensity_prod (fun _ : I ↦ entryDensity W) (fun _ ↦ measurable_entryDensity W)
      (fun _ ↦ by rw [← entryLaw_eq_withDensity hW]; infer_instance)
  let g (r : R) (u : SchurFlagFreeLabel S q r → ℂ) := ∏ j, entryDensity W (u j)
  have hg (r : R) : Measurable (g r) := Finset.measurable_fun_prod _ (fun j _ ↦
    (measurable_entryDensity W).comp (measurable_pi_apply j))
  have hFree : (Measure.pi (fun r : R ↦ Measure.pi
      (fun _ : SchurFlagFreeLabel S q r ↦ entryLaw W))) =
      (volume : Measure (SchurFlagFreeRows S q)).withDensity
        (fun x ↦ ∏ r, ∏ j : SchurFlagFreeLabel S q r, entryDensity W (x r j)) := by
    let I := Σ r : R, SchurFlagFreeLabel S q r
    let c := MeasurableEquiv.piCurry (fun (r : R) (_ : SchurFlagFreeLabel S q r) ↦ ℂ)
    let d (x : SchurFlagFreeRows S q) := ∏ r, g r (x r)
    have hd : Measurable d := Finset.measurable_fun_prod _ (fun r _ ↦ (hg r).comp (measurable_pi_apply r))
    have hlaw := measurePreserving_piCurry (fun (r : R) (_ : SchurFlagFreeLabel S q r) ↦ entryLaw W)
    have hvol := measurePreserving_piCurry (fun (r : R) (_ : SchurFlagFreeLabel S q r) ↦ (volume : Measure ℂ))
    apply Measure.ext_of_lintegral
    intro F hF
    change (∫⁻ x, F x ∂Measure.pi (fun r : R ↦ Measure.pi
      (fun _ : SchurFlagFreeLabel S q r ↦ entryLaw W))) = ∫⁻ x, F x ∂volume.withDensity d
    rw [← hlaw.lintegral_comp hF,hpi I]
    change (∫⁻ x : I → ℂ, (F ∘ c) x ∂volume.withDensity (fun u ↦ ∏ i, entryDensity W (u i))) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ _ (hF.comp c.measurable),
      lintegral_withDensity_eq_lintegral_mul _ hd hF]
    · change (∫⁻ x : I → ℂ, (∏ i, entryDensity W (x i)) * F (c x)) = ∫⁻ x, d x * F x
      change (∫⁻ x : I → ℂ, (∏ i, entryDensity W (x i)) * F (c x)) =
        ∫⁻ x, (d * F) x ∂Measure.pi (fun r : R ↦ Measure.pi (fun _ : SchurFlagFreeLabel S q r ↦ volume))
      rw [← hvol.lintegral_comp (hd.mul hF)]
      apply lintegral_congr
      intro x
      change (∏ i, entryDensity W (x i)) * F (c x) = d (c x) * F (c x)
      rw [Fintype.prod_sigma]
      rfl
    · exact Finset.measurable_fun_prod _ (fun i _ ↦
        (measurable_entryDensity W).comp (measurable_pi_apply i))
  rw [schurFlagSplitLaw,hpi (SchurFlagChartIndex k m),hFree,prod_withDensity]
  · rfl
  · exact Finset.measurable_fun_prod _ (fun i _ ↦
      (measurable_entryDensity W).comp (measurable_pi_apply i))
  · exact Finset.measurable_fun_prod _ (fun r _ ↦ (hg r).comp (measurable_pi_apply r))

end NHBandPoisson
