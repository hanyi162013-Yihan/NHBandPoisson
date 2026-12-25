module

public import NHBandPoisson.GinibreSpectralHeatBridge
public import Mathlib.MeasureTheory.Group.LIntegral

/-! The ordered product of independent heat increments has the
heat law at the sum of their times. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

section Semigroup

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

set_option maxHeartbeats 2200000 in
theorem lintegral_ginibreHeatSemigroup_mul (μ : Measure G) [SigmaFinite μ]
    [μ.IsMulLeftInvariant] (p : ℝ → G → ℝ≥0∞)
    (hMeas : ∀ t, Measurable (p t)) (hSG : ginibreKernelConvolutionSemigroup μ p)
    {s t : ℝ} (hs : 0<s) (ht : 0<t) [SFinite (μ.withDensity (p t))]
    (f : G → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, ∫⁻ y, f (x*y) ∂μ.withDensity (p t) ∂μ.withDensity (p s))=
      ∫⁻ z, f z ∂μ.withDensity (p (s+t)) := by
  let F (z : G × G) := p s z.1*(p t (z.1⁻¹*z.2)*f z.2)
  have hF : Measurable F := ((hMeas s).comp measurable_fst).mul
    (((hMeas t).comp (measurable_fst.inv.mul measurable_snd)).mul (hf.comp measurable_snd))
  have hf₂ : Measurable (fun x : G ↦ ∫⁻ y, f (x*y) ∂μ.withDensity (p t)) :=
    Measurable.lintegral_prod_right' (hf.comp (measurable_fst.mul measurable_snd))
  rw [lintegral_withDensity_eq_lintegral_mul _ (hMeas s) hf₂,
    lintegral_withDensity_eq_lintegral_mul _ (hMeas (s+t)) hf]
  calc
    _ = ∫⁻ x, ∫⁻ z, F (x,z) ∂μ ∂μ := by
      apply lintegral_congr
      intro x
      change p s x*(∫⁻ y, f (x*y) ∂μ.withDensity (p t))=_
      have hfx : Measurable (fun y ↦ f (x*y)) := hf.comp (measurable_const.mul measurable_id)
      rw [lintegral_withDensity_eq_lintegral_mul _ (hMeas t) hfx]
      have hMeasX : Measurable (fun z ↦ p t (x⁻¹*z)*f z) :=
        ((hMeas t).comp (measurable_const.mul measurable_id)).mul hf
      have he : (∫⁻ y, p t y*f (x*y) ∂μ)=∫⁻ z, p t (x⁻¹*z)*f z ∂μ := by
        simpa only [inv_mul_cancel_left] using
          (lintegral_mul_left_eq_self (μ:=μ) (fun z ↦ p t (x⁻¹*z)*f z) x)
      simp only [Pi.mul_apply]
      rw [he,← lintegral_const_mul _ hMeasX]
    _ = ∫⁻ z, ∫⁻ x, F (x,z) ∂μ ∂μ := lintegral_lintegral_swap hF.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro z
      have hMeasZ : Measurable (fun x ↦ p s x*p t (x⁻¹*z)) :=
        (hMeas s).mul ((hMeas t).comp (measurable_id.inv.mul measurable_const))
      simp only [F,← mul_assoc]
      rw [lintegral_mul_const _ hMeasZ,hSG s t hs ht z]
      rfl

set_option maxHeartbeats 3900000 in
theorem lintegral_ginibreHeatSemigroup_schedule_orderedProduct (μ : Measure G) [SigmaFinite μ]
    [μ.IsMulLeftInvariant] (p : ℝ → G → ℝ≥0∞)
    (hMeas : ∀ t, Measurable (p t)) (hSG : ginibreKernelConvolutionSemigroup μ p)
    (hProb : ∀ t, 0<t → IsProbabilityMeasure (μ.withDensity (p t)))
    (n : ℕ) (s : Fin (n+1)→ℝ) (hs : ∀ i,0<s i)
    (f : G→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : Fin (n+1)→G,f (ginibreOrderedFinProduct x)
      ∂Measure.pi (fun i ↦ μ.withDensity (p (s i)))) =
      ∫⁻ y,f y ∂μ.withDensity (p (∑ i,s i)) := by
  induction n generalizing f with
  | zero =>
    let η (i : Fin 1) := μ.withDensity (p (s i))
    let _ : ∀ i,IsProbabilityMeasure (η i) := fun i ↦ hProb _ (hs i)
    have hEval : MeasurePreserving (Function.eval 0) (Measure.pi η) (η 0) :=
      measurePreserving_eval _ _
    have he (x : Fin 1→G) : ginibreOrderedFinProduct x=x 0 := by
      rw [ginibreOrderedFinProduct_succ,ginibreOrderedFinProduct_zero,mul_one]
    rw [show (∑ i,s i)=s 0 by simp [Fin.sum_univ_succ]]
    simp only [he]
    exact hEval.lintegral_comp hf
  | succ n ih =>
    let η (i : Fin (n+2)) := μ.withDensity (p (s i))
    let _ : ∀ i,IsProbabilityMeasure (η i) := fun i ↦ hProb _ (hs i)
    let _ : ∀ i,SigmaFinite (η i) := fun _ ↦ inferInstance
    let ν := Measure.pi (fun i : Fin (n+1) ↦ η i.succ)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2) ↦ G) 0
    let F (z : G × (Fin (n+1)→G)) := f (z.1*ginibreOrderedFinProduct z.2)
    have hF : Measurable F := hf.comp
      (measurable_fst.mul ((measurable_ginibreOrderedFinProduct _).comp measurable_snd))
    have he : MeasurePreserving e.symm ((η 0).prod ν) (Measure.pi η) := by
      simpa only [Fin.succAbove_zero] using (measurePreserving_piFinSuccAbove η 0).symm
    let t := ∑ i : Fin (n+1),s i.succ
    have ht : 0<t := Finset.sum_pos (fun i _ ↦ hs i.succ) Finset.univ_nonempty
    let _ : IsProbabilityMeasure (μ.withDensity (p t)) := hProb t ht
    calc
      _ = ∫⁻ z,F z ∂(η 0).prod ν := by
        rw [← he.lintegral_comp_emb e.symm.measurableEmbedding]
        apply lintegral_congr
        intro z
        simp [F,e,ginibreOrderedFinProduct_succ,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
      _ = ∫⁻ x,∫⁻ y,f (x*y) ∂μ.withDensity (p t) ∂η 0 := by
        rw [lintegral_prod _ hF.aemeasurable]
        apply lintegral_congr
        intro x
        exact ih (fun i ↦ s i.succ) (fun i ↦ hs i.succ)
          (fun y ↦ f (x*y)) (hf.comp (measurable_const.mul measurable_id))
      _ = _ := by
        rw [Fin.sum_univ_succ]
        exact lintegral_ginibreHeatSemigroup_mul μ p hMeas hSG (hs 0) ht f hf

theorem lintegral_ginibreHeatSemigroup_orderedProduct (μ : Measure G) [SigmaFinite μ]
    [μ.IsMulLeftInvariant] (p : ℝ → G → ℝ≥0∞)
    (hMeas : ∀ t, Measurable (p t)) (hSG : ginibreKernelConvolutionSemigroup μ p)
    (hProb : ∀ t, 0<t → IsProbabilityMeasure (μ.withDensity (p t)))
    {τ : ℝ} (hτ : 0<τ) (n : ℕ) (f : G → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : Fin (n+1) → G, f (ginibreOrderedFinProduct x)
      ∂Measure.pi (fun _ : Fin (n+1) ↦ μ.withDensity (p τ)))=
      ∫⁻ y, f y ∂μ.withDensity (p ((n+1:ℝ)*τ)) := by
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ] using
    lintegral_ginibreHeatSemigroup_schedule_orderedProduct μ p hMeas hSG hProb n
      (fun _ ↦ τ) (fun _ ↦ hτ) f hf

end Semigroup

theorem lintegral_ginibreSpectralHeatStep_orderedProduct (k n : ℕ) {τ : ℝ} (hτ : 0<τ)
    (f : ComplexUnitary (Fin k) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : Fin (n+1) → ComplexUnitary (Fin k), f (ginibreOrderedFinProduct x)
      ∂Measure.pi (fun _ : Fin (n+1) ↦ (complexUnitaryHaar (Fin k)).withDensity (ginibreSpectralHeatKernel k τ)))=
    ∫⁻ y, f y ∂(complexUnitaryHaar (Fin k)).withDensity (ginibreSpectralHeatKernel k ((n+1:ℝ)*τ)) :=
  lintegral_ginibreHeatSemigroup_orderedProduct (complexUnitaryHaar (Fin k)) (ginibreSpectralHeatKernel k)
    (measurable_ginibreSpectralHeatKernel k) (ginibreKernelConvolutionSemigroup_spectralHeat k)
    (fun _ ht ↦ isProbabilityMeasure_ginibreSpectralHeatStep k _ ht) hτ n f hf

end NHBandPoisson
