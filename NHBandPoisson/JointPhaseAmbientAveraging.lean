module

public import NHBandPoisson.JointPhaseOverlapPhaseAverage

/-! Integrating the phase average over all coordinates gives the
unrotated ambient integral. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal Matrix

namespace NHBandPoisson

variable {n : ℕ}

theorem volume_phasePrefixAngles_univ (n : ℕ) :
    (volume : Measure (Fin n → PhaseAngleCircle)) Set.univ=ENNReal.ofReal (2*Real.pi)^n := by
  rw [volume_pi,Measure.pi_univ]
  simp only [PhaseAngleCircle,AddCircle.measure_univ,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem lintegral_pathPhasePrefixRotate_average (H : (Fin (2*n+1) → ℂ) → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ g, ∫⁻ θ : Fin n → PhaseAngleCircle, H (pathPhaseRotateCoordinates (pathPhasePrefixUnit θ) g))=
      (volume : Measure (Fin n → PhaseAngleCircle)) Set.univ*(∫⁻ g, H g) := by
  let f (p : (Fin n → PhaseAngleCircle) × (Fin (2*n+1) → ℂ)) :=
    H (pathPhaseRotateCoordinates (pathPhasePrefixUnit p.1) p.2)
  have hf : Measurable f := hH.comp continuous_pathPhasePrefixRotate.measurable
  rw [← lintegral_lintegral_swap (f := fun θ g ↦ f (θ,g)) hf.aemeasurable]
  have hInv (θ : Fin n → PhaseAngleCircle) : (∫⁻ g, f (θ,g))=∫⁻ g, H g :=
    (measurePreserving_pathPhaseRotateCoordinates (pathPhasePrefixUnit θ) (norm_pathPhasePrefixUnit θ)).lintegral_comp hH
  simp_rw [hInv,lintegral_const]
  exact mul_comm _ _

theorem lintegral_pathPhaseOverlap_le_envelope (W : ℕ) (σ : ℝ≥0) (u t : Fin (n+1) → ℝ)
    (hu : ∀ i, 0<u i) (ht : ∀ i, 0<t i) (z : ℂ) (κ : ℝ) {M width : ℝ}
    (hM₀ : 0≤M) (hW : 0≤width) (hM : ∀ i, (∑ j, ‖pathPhaseGram u t κ z i j‖)≤M)
    (a : Fin (n+1) → ℂ) :
    let F := pathPhaseAlignedGibbsWeight W σ u t z κ width
    (∫⁻ g, F g*ENNReal.ofReal ((pathPhaseOverlap width a g)^2))≤
      ENNReal.ofReal pathPhaseOverlapMultiplierConstant*
        (∫⁻ g, F g*ENNReal.ofReal ((pathPhaseOverlapEnvelope 9 M width a g)^2)) := by
  intro F
  let O (g : Fin (2*n+1) → ℂ) := ENNReal.ofReal ((pathPhaseOverlap width a g)^2)
  let E (g : Fin (2*n+1) → ℂ) := ENNReal.ofReal
    (pathPhaseOverlapMultiplierConstant*(pathPhaseOverlapEnvelope 9 M width a g)^2)
  let V := (volume : Measure (Fin n → PhaseAngleCircle)) Set.univ
  let R (θ : Fin n → PhaseAngleCircle) := pathPhaseRotateCoordinates (pathPhasePrefixUnit θ)
  have hV : V=ENNReal.ofReal (2*Real.pi)^n := volume_phasePrefixAngles_univ n
  have hV₀ : V≠0 := by rw [hV]; positivity
  have hV₁ : V≠⊤ := by rw [hV]; finiteness
  have hF : Measurable F := measurable_pathPhaseAlignedGibbsWeight _ _ _ _ _ _ _
  have hO : Measurable O := ((continuous_pathPhaseOverlap width a).pow 2).measurable.ennreal_ofReal
  have hE : Measurable E := (continuous_const.mul
    ((continuous_pathPhaseOverlapEnvelope 9 M width a).pow 2)).measurable.ennreal_ofReal
  have hPoint (g : Fin (2*n+1) → ℂ) :
      (∫⁻ θ, F (R θ g)*O (R θ g))≤E g*(∫⁻ θ, F (R θ g)) :=
    lintegral_pathPhaseOverlap_phases_le W σ u t hu ht z κ hM₀ hW hM a g
  have hInvariance (θ : Fin n → PhaseAngleCircle) (g : Fin (2*n+1) → ℂ) : E (R θ g)=E g := by
    unfold E R
    rw [pathPhaseOverlapEnvelope_rotate _ _ _ _ g _ (norm_pathPhasePrefixUnit θ)]
  have hEq (g : Fin (2*n+1) → ℂ) : E g*(∫⁻ θ, F (R θ g))=∫⁻ θ, F (R θ g)*E (R θ g) := by
    have hR : Measurable (fun θ ↦ R θ g) :=
      (continuous_pathPhasePrefixRotate.comp (continuous_id.prodMk continuous_const)).measurable
    simp_rw [hInvariance,mul_comm (F _)]
    have hf : Measurable (fun θ : Fin n → PhaseAngleCircle ↦ F (R θ g)) := hF.comp hR
    exact (lintegral_const_mul (μ := volume) (E g) hf).symm
  have hI := lintegral_mono (μ := (volume : Measure (Fin (2*n+1) → ℂ))) hPoint
  simp only [hEq] at hI
  have hl : (∫⁻ g, ∫⁻ θ, F (R θ g)*O (R θ g))=V*(∫⁻ g, F g*O g) :=
    lintegral_pathPhasePrefixRotate_average (fun g ↦ F g*O g) (hF.mul hO)
  have hr : (∫⁻ g, ∫⁻ θ, F (R θ g)*E (R θ g))=V*(∫⁻ g, F g*E g) :=
    lintegral_pathPhasePrefixRotate_average (fun g ↦ F g*E g) (hF.mul hE)
  rw [hl,hr] at hI
  have hFin : (∫⁻ g, F g*O g)≤∫⁻ g, F g*E g :=
    (ENNReal.mul_le_mul_iff_left hV₀ hV₁).mp (by simpa only [mul_comm V] using hI)
  have hConst₀ : 0≤pathPhaseOverlapMultiplierConstant := sq_nonneg _
  have hEnv : Measurable (fun g ↦ ENNReal.ofReal ((pathPhaseOverlapEnvelope 9 M width a g)^2)) :=
    ((continuous_pathPhaseOverlapEnvelope 9 M width a).pow 2).measurable.ennreal_ofReal
  simp only [E,ENNReal.ofReal_mul hConst₀,mul_left_comm (F _)] at hFin
  have hMeas : Measurable (fun g ↦ F g*ENNReal.ofReal ((pathPhaseOverlapEnvelope 9 M width a g)^2)) :=
    hF.mul hEnv
  exact hFin.trans_eq (lintegral_const_mul (μ := volume) _ hMeas)

end NHBandPoisson
