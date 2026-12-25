module

public import NHBandPoisson.CrossoverArcGaussianShift
public import NHBandPoisson.CrossoverArcWindowMeasurability

/-! Conditional on the centered matrix, the independent Gaussian shift
gives an exact Campbell density for the arc-pencil roots. -/

@[expose] public noncomputable section

open MeasureTheory Polynomial Set
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

theorem lintegral_crossoverArc_gaussian_translated_label_sum {J : Type*} [Fintype J]
    (root : J→ℂ) {σ : ℝ≥0} (hσ : 0<σ)
    (g : ℂ × ℂ→ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ s,∑ j : J,g (root j,root j+s) ∂circularGaussian σ)=
      ∫⁻ u,∑ j : J,circularGaussianDensity σ (u-root j)*g (root j,u) := by
  classical
  have h₁ (r : ℂ) : Measurable (fun s ↦ g (r,r+s)) :=
    hg.comp (measurable_const.prodMk (measurable_const.add measurable_id))
  have h₂ (r : ℂ) : Measurable (fun u ↦ circularGaussianDensity σ (u-r)*g (r,u)) :=
    ((measurable_circularGaussianDensity σ).comp (measurable_id.sub measurable_const)).mul
      (hg.comp (measurable_const.prodMk measurable_id))
  rw [lintegral_finsetSum (f:=fun j s ↦ g (root j,root j+s)) _ (fun j _ ↦ h₁ (root j)),
    lintegral_finsetSum (f:=fun j u ↦ circularGaussianDensity σ (u-root j)*g (root j,u)) _
      (fun j _ ↦ h₂ (root j))]
  apply Finset.sum_congr rfl
  intro j _
  let r := root j
  rw [circularGaussian_eq_withDensity hσ.ne',lintegral_withDensity_eq_lintegral_mul _
    (measurable_circularGaussianDensity σ) (h₁ r)]
  rw [← lintegral_add_left_eq_self
    (f:=fun u ↦ circularGaussianDensity σ (u-r)*g (r,u)) r]
  apply lintegral_congr
  intro s
  rw [add_sub_cancel_left]
  rfl

theorem lintegral_crossoverArc_gaussian_translated_root_sum (p : ℂ[X]) {σ : ℝ≥0} (hσ : 0<σ)
    (g : ℂ × ℂ→ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ s,∑ r∈p.roots.toFinset,g (r,r+s) ∂circularGaussian σ)=
      ∫⁻ u,∑ r∈p.roots.toFinset,circularGaussianDensity σ (u-r)*g (r,u) := by
  classical
  have h₁ (s : ℂ) : (∑ r : p.roots.toFinset,g (r,r+s))=∑ r∈p.roots.toFinset,g (r,r+s) :=
    Finset.sum_coe_sort _ (fun r ↦ g (r,r+s))
  have h₂ (u : ℂ) : (∑ r : p.roots.toFinset,circularGaussianDensity σ (u-r)*g (r,u))=
      ∑ r∈p.roots.toFinset,circularGaussianDensity σ (u-r)*g (r,u) :=
    Finset.sum_coe_sort _ (fun r ↦ circularGaussianDensity σ (u-r)*g (r,u))
  simpa only [h₁,h₂] using lintegral_crossoverArc_gaussian_translated_label_sum
    (fun r : p.roots.toFinset ↦ r.val) hσ g hg

theorem lintegral_crossoverRingArcGaussianShift_root_sum {W l : ℕ} (hW : 0<W)
    (arc : Finset (Fin l)) (hArc : arc.Nonempty) (A : BandMatrix W l) (a : Fin l→ℂ)
    {ε : ℂ} (hε : ε≠0) (g : ℂ × ℂ→ℝ≥0∞) (hg : Measurable g) :
    let p := crossoverRingArcPencilPolynomial arc A a ε
    let σ := crossoverArcGaussianShiftVariance W arc*‖ε⁻¹‖₊^2
    (∫⁻ s,∑ r∈p.roots.toFinset,g (r,r+s/ε) ∂circularGaussian (crossoverArcGaussianShiftVariance W arc))=
      ∫⁻ u,∑ r∈p.roots.toFinset,circularGaussianDensity σ (u-r)*g (r,u) := by
  classical
  intro p σ
  have hσ : 0<σ := mul_pos (crossoverArcGaussianShiftVariance_pos arc hW hArc)
    (pow_pos (nnnorm_pos.mpr (inv_ne_zero hε)) _)
  let f (t : ℂ) := ∑ r∈p.roots.toFinset,g (r,r+t)
  have hf : Measurable f := Finset.measurable_fun_sum _ fun _ _ ↦
    hg.comp (measurable_const.prodMk (measurable_const.add measurable_id))
  have hDiv : Measurable (fun s : ℂ ↦ s/ε) := (continuous_id.div_const _).measurable
  change (∫⁻ s,f (s/ε) ∂circularGaussian (crossoverArcGaussianShiftVariance W arc))=_
  rw [← lintegral_map hf hDiv,map_crossoverArcShift_div]
  exact lintegral_crossoverArc_gaussian_translated_root_sum p hσ g hg

end NHBandPoisson
