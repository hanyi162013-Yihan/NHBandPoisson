module

public import NHBandPoisson.PoissonBoundedGaussianTranslation
public import Mathlib.MeasureTheory.Measure.DiracProba

/-! An independent standard circular Gaussian remains independent of a
Poisson configuration after it is used to translate that configuration. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

def gaussianTraceTranslatedPlanarLaw (r : ℝ) (P : ProbabilityMeasure PlanarVagueMeasure) :
    ProbabilityMeasure (ℂ × PlanarVagueMeasure) :=
  ((circularGaussianProbability 1).prod P).map
    (fun p ↦ (p.1,PlanarVagueMeasure.translate (-((r:ℂ)*p.1)) p.2))

theorem continuous_gaussianTraceTranslatedPlanarLaw :
    Continuous (fun p : ℝ × ProbabilityMeasure PlanarVagueMeasure ↦
      gaussianTraceTranslatedPlanarLaw p.1 p.2) := by
  let F (p : ℝ × ℂ × PlanarVagueMeasure) :=
    (p.2.1,PlanarVagueMeasure.translate (-((p.1:ℂ)*p.2.1)) p.2.2)
  have hF : Continuous F := continuous_snd.fst.prodMk
    (PlanarVagueMeasure.continuous_translate_joint.comp
      (continuous_snd.snd.prodMk
        (((Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd.fst).neg)))
  let G (a : ℝ × ProbabilityMeasure PlanarVagueMeasure) :=
    (diracProba a.1).prod ((circularGaussianProbability 1).prod a.2)
  have hGP : Continuous (fun p : ℝ × ProbabilityMeasure PlanarVagueMeasure ↦
      (circularGaussianProbability 1).prod p.2) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_const.prodMk continuous_snd)
  have hG : Continuous G := ProbabilityMeasure.continuous_prod.comp
    ((continuous_diracProba.comp continuous_fst).prodMk hGP)
  have hEq (p : ℝ × ProbabilityMeasure PlanarVagueMeasure) :
      (G p).map F = gaussianTraceTranslatedPlanarLaw p.1 p.2 := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((Measure.dirac p.1).prod ((circularGaussian 1).prod (p.2 : Measure PlanarVagueMeasure))).map F = _
    rw [Measure.dirac_prod, Measure.map_map hF.measurable ((continuous_const.prodMk continuous_id).measurable
      (f := Prod.mk p.1))]
    rfl
  exact ((ProbabilityMeasure.continuous_map hF).comp hG).congr hEq

theorem gaussianTraceTranslatedPlanarLaw_unitPlanarPoissonLaw (r : ℝ) :
    gaussianTraceTranslatedPlanarLaw r unitPlanarPoissonLaw =
      (circularGaussianProbability 1).prod unitPlanarPoissonLaw := by
  let Q := (unitPlanarPoissonLaw : Measure PlanarVagueMeasure)
  let γ := circularGaussian 1
  let F (p : ℂ × PlanarVagueMeasure) :=
    (p.1,PlanarVagueMeasure.translate (-((r:ℂ)*p.1)) p.2)
  have hF : Measurable F := (continuous_fst.prodMk
    (PlanarVagueMeasure.continuous_translate_joint.comp
      (continuous_snd.prodMk ((continuous_const.mul continuous_fst).neg)))).measurable
  apply ProbabilityMeasure.toMeasure_injective
  change (γ.prod Q).map F = γ.prod Q
  apply Measure.ext_of_lintegral
  intro H hH
  rw [lintegral_map hH hF]
  change (∫⁻ p,(H ∘ F) p ∂γ.prod Q) = ∫⁻ p,H p ∂γ.prod Q
  rw [lintegral_prod _ (hH.comp hF).aemeasurable,lintegral_prod _ hH.aemeasurable]
  apply lintegral_congr
  intro g
  let T := PlanarVagueMeasure.translate (-((r:ℂ)*g))
  have hT := (PlanarVagueMeasure.continuous_translate_fixed (-((r:ℂ)*g))).measurable
  have hG : Measurable (fun p : PlanarVagueMeasure ↦ H (g,p)) := hH.comp
    (measurable_const.prodMk measurable_id)
  have hQ : Q.map T = Q := congrArg (fun P : ProbabilityMeasure PlanarVagueMeasure ↦
    (P : Measure PlanarVagueMeasure)) (unitPlanarPoissonLaw_map_translate _)
  calc
    (∫⁻ p,(H ∘ F) (g,p) ∂Q) = ∫⁻ p,H (g,p) ∂Q.map T := (lintegral_map hG hT).symm
    _ = _ := by rw [hQ]

theorem tendsto_gaussianTraceTranslatedPlanarLaw
    (P : ℕ → ProbabilityMeasure PlanarVagueMeasure) (r : ℕ → ℝ)
    (hP : Tendsto P atTop (𝓝 unitPlanarPoissonLaw))
    (hr : ∀ n, 0 ≤ r n) {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ᶠ n in atTop, r n ≤ C) :
    Tendsto (fun n ↦ gaussianTraceTranslatedPlanarLaw (r n) (P n)) atTop
      (𝓝 ((circularGaussianProbability 1).prod unitPlanarPoissonLaw)) := by
  let r' (n : ℕ) := min (r n) C
  have hEq : (fun n ↦ gaussianTraceTranslatedPlanarLaw (r' n) (P n)) =ᶠ[atTop]
      (fun n ↦ gaussianTraceTranslatedPlanarLaw (r n) (P n)) :=
    hBound.mono fun n hn ↦ congrArg (fun a ↦ gaussianTraceTranslatedPlanarLaw a (P n)) (min_eq_left hn)
  apply Tendsto.congr' hEq
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  obtain ⟨r₀,_,ψ,hψ,hR⟩ := (isCompact_Icc (a := (0:ℝ)) (b := C)).isSeqCompact
    (x := r' ∘ φ) (fun n ↦ ⟨le_min (hr (φ n)) hC,min_le_right _ _⟩)
  have hP' := hP.comp (hφ.comp hψ.tendsto_atTop)
  have h := (continuous_gaussianTraceTranslatedPlanarLaw.tendsto (r₀,unitPlanarPoissonLaw)).comp
    (hR.prodMk_nhds hP')
  rw [show gaussianTraceTranslatedPlanarLaw r₀ unitPlanarPoissonLaw =
    (circularGaussianProbability 1).prod unitPlanarPoissonLaw from
      gaussianTraceTranslatedPlanarLaw_unitPlanarPoissonLaw r₀] at h
  exact ⟨ψ,h⟩

end NHBandPoisson

