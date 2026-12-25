module

public import NHBandPoisson.MarkedPoissonAnnulus

/-! The annular Poisson transform applies to arbitrary nonnegative
measurable energies on spectral positions and uniform locations. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson.MarkedPoissonAnnulus

open PlanarPoissonWindow (support positions rate region map_positions area_ne_zero area_ne_top)

theorem integral_measurableEnergy_laplace (m : ℕ) {F : ℂ×ℝ→ℝ}
    (hF : Measurable F) (h₀ : ∀ p,0≤F p) :
    (∫ p,poissonIIDLaplace (fun q : support m×ℝ ↦ F (q.1.val,q.2)) p ∂law m)=
      Real.exp (-(∫ w in region m,∫ t,1-Real.exp (-F (w,t)) ∂uniformBlockLocationLaw)) := by
  let ν := (positions m).prod uniformBlockLocationLaw
  let a (q : support m×ℝ) := (q.1.val,q.2)
  have ha : Measurable a :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  let K (p : ℂ×ℝ) := 1-Real.exp (-F p)
  have hK : Measurable K := measurable_const.sub (Real.continuous_exp.measurable.comp hF.neg)
  have hRange (p : ℂ×ℝ) : K p∈Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (h₀ p))),
      sub_le_self _ (Real.exp_pos _).le⟩
  have hI : Integrable (fun q ↦ K (a q)) ν := by
    apply Integrable.of_bound (hK.comp ha).aestronglyMeasurable 1
    exact ae_of_all _ fun q ↦ by
      change ‖K (a q)‖≤1
      rw [Real.norm_of_nonneg (hRange (a q)).1]
      exact (hRange (a q)).2
  let J (w : ℂ) := ∫ t,K (w,t) ∂uniformBlockLocationLaw
  have hJ : Measurable J := hK.stronglyMeasurable.integral_prod_right'.measurable
  change (∫ p,poissonIIDLaplace (F ∘ a) p ∂poissonIIDLaw (rate m) ν)=_
  rw [integral_poissonIIDLaplace _ _ (hF.comp ha) (fun q ↦ h₀ (a q))]
  change Real.exp (-((rate m:ℝ)*(∫ q,K (a q) ∂ν)))=_
  rw [integral_prod _ hI]
  change Real.exp (-((rate m:ℝ)*(∫ p : support m,J p.val ∂positions m)))=_
  rw [← integral_map (μ:=positions m) measurable_subtype_coe.aemeasurable hJ.aestronglyMeasurable,
    map_positions,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  have hMass : (volume (region m)).toReal≠0 :=
    ENNReal.toReal_ne_zero.mpr ⟨area_ne_zero m,area_ne_top m⟩
  change Real.exp (-((volume (region m)).toReal*(((volume (region m)).toReal)⁻¹*
    (∫ w in region m,J w))))=_
  rw [← mul_assoc,mul_inv_cancel₀ hMass,one_mul]

end NHBandPoisson.MarkedPoissonAnnulus
