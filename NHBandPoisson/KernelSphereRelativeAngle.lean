module

public import NHBandPoisson.KernelSphereFirstCoordinate

/-! Two independent unitary-invariant block directions have the relative
angle density used in the joint constraint law. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix ComplexConjugate

namespace NHBandPoisson

theorem lintegral_kernelSphere_inner_left (k : ℕ) (l : Fin (k+2) → ℂ)
    (hl : directionLengthSq l=1) {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ r, F (∑ i, conj (l i)*r i) ∂kernelSphereLaw (Fin (k+2))) =
      ∫⁻ w, kernelSphereFirstDensity k w*F w := by
  obtain ⟨U,hU,hU',hRow⟩ := exists_unitary_row 0 l hl
  let ν := kernelSphereLaw (Fin (k+2))
  let G (r : Fin (k+2) → ℂ) := F (r 0)
  have hG : Measurable G := hF.comp (measurable_pi_apply _)
  have hProduct (r : Fin (k+2) → ℂ) : (U *ᵥ r) 0=∑ i, conj (l i)*r i := by
    simp only [Matrix.mulVec,dotProduct,hRow]
  change _=_
  simp_rw [← hProduct]
  exact ((kernelSphereLaw_measurePreserving_mulVec U hU).lintegral_comp hG).trans
    (lintegral_kernelSphere_firstCoordinate k hF)

theorem lintegral_kernelSphere_relativeAngle (k : ℕ) {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    let ν := kernelSphereLaw (Fin (k+2))
    (∫⁻ p, F (∑ i, conj (p.1 i)*p.2 i) ∂ν.prod ν)=
      ∫⁻ w, kernelSphereFirstDensity k w*F w := by
  let ν := kernelSphereLaw (Fin (k+2))
  let G (p : (Fin (k+2) → ℂ) × (Fin (k+2) → ℂ)) := F (∑ i, conj (p.1 i)*p.2 i)
  have hG : Measurable G := hF.comp (by
    apply Finset.measurable_sum
    intro i _
    exact (Complex.continuous_conj.measurable.comp ((measurable_pi_apply i).comp measurable_fst)).mul
      ((measurable_pi_apply i).comp measurable_snd))
  change (∫⁻ p, G p ∂ν.prod ν)=_
  rw [lintegral_prod _ hG.aemeasurable]
  have h : ∀ᵐ l ∂ν, (∫⁻ r, G (l,r) ∂ν)=∫⁻ w, kernelSphereFirstDensity k w*F w := by
    filter_upwards [ae_kernelSphereLaw_length_eq_one (I:=Fin (k+2))] with l hl
    exact lintegral_kernelSphere_inner_left k l hl hF
  rw [lintegral_congr_ae h,lintegral_const,measure_univ,mul_one]

theorem kernelSphereLaw_map_relativeAngle (k : ℕ) :
    let ν := kernelSphereLaw (Fin (k+2))
    (ν.prod ν).map (fun p ↦ ∑ i, conj (p.1 i)*p.2 i)=volume.withDensity (kernelSphereFirstDensity k) := by
  dsimp only
  ext S hS
  let F : ℂ → ℝ≥0∞ := S.indicator 1
  have hF : Measurable F := measurable_const.indicator hS
  have hM : Measurable (fun p : (Fin (k+2) → ℂ) × (Fin (k+2) → ℂ) ↦
      ∑ i, conj (p.1 i)*p.2 i) := by
    apply Finset.measurable_sum
    intro i _
    exact (Complex.continuous_conj.measurable.comp ((measurable_pi_apply i).comp measurable_fst)).mul
      ((measurable_pi_apply i).comp measurable_snd)
  rw [← lintegral_indicator_one hS,lintegral_map hF hM]
  rw [lintegral_kernelSphere_relativeAngle k hF]
  change (∫⁻ w : ℂ, (kernelSphereFirstDensity k * F) w)=_
  rw [← lintegral_withDensity_eq_lintegral_mul _ (measurable_kernelSphereFirstDensity k) hF]
  exact lintegral_indicator_one hS

end NHBandPoisson
