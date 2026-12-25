module

public import NHBandPoisson.JointPhaseRotatedDensity
public import NHBandPoisson.JointPhaseSampleOverlap
public import NHBandPoisson.PhaseNoiseAverage

/-! The phase-averaged overlap numerator for the explicit aligned
density is bounded by the phase-averaged mass times a local envelope. -/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal Matrix

namespace NHBandPoisson

variable {n : ℕ}

theorem continuous_pathPhaseOverlapAmplitude (a : Fin (n+1) → ℂ) :
    Continuous (pathPhaseOverlapAmplitude a) := by
  unfold pathPhaseOverlapAmplitude
  fun_prop

theorem continuous_pathPhaseOverlap (width : ℝ) (a : Fin (n+1) → ℂ) :
    Continuous (pathPhaseOverlap width a) := by
  unfold pathPhaseOverlap
  have h := continuous_pathPhaseOverlapAmplitude a
  fun_prop

theorem continuous_pathPhaseOverlapEnvelope (r : ℕ) (M width : ℝ) (a : Fin (n+1) → ℂ) :
    Continuous (pathPhaseOverlapEnvelope r M width a) := by
  unfold pathPhaseOverlapEnvelope
  fun_prop

theorem pathPhaseOverlapEnvelope_rotate (r : ℕ) (M width : ℝ) (a : Fin (n+1) → ℂ)
    (g : Fin (2*n+1) → ℂ) (ε : Fin (n+1) → ℂ) (hε : ∀ j, ‖ε j‖=1) :
    pathPhaseOverlapEnvelope r M width a (pathPhaseRotateCoordinates ε g)=
      pathPhaseOverlapEnvelope r M width a g := by
  simp only [pathPhaseOverlapEnvelope,pathPhaseRotateCoordinates,norm_mul,hε,one_mul]

theorem lintegral_pathPhaseOverlap_phases_le (W : ℕ) (σ : ℝ≥0) (u t : Fin (n+1) → ℝ)
    (hu : ∀ i, 0<u i) (ht : ∀ i, 0<t i) (z : ℂ) (κ : ℝ) {M width : ℝ}
    (hM₀ : 0≤M) (hW : 0≤width) (hM : ∀ i, (∑ j, ‖pathPhaseGram u t κ z i j‖)≤M)
    (a : Fin (n+1) → ℂ) (g : Fin (2*n+1) → ℂ) :
    let F := pathPhaseAlignedGibbsWeight W σ u t z κ width
    let R (θ : Fin n → PhaseAngleCircle) := pathPhaseRotateCoordinates (pathPhasePrefixUnit θ) g
    (∫⁻ θ, F (R θ)*ENNReal.ofReal ((pathPhaseOverlap width a (R θ))^2))≤
      ENNReal.ofReal (pathPhaseOverlapMultiplierConstant*(pathPhaseOverlapEnvelope 9 M width a g)^2)*
        (∫⁻ θ, F (R θ)) := by
  intro F R
  let A := pathPhaseGram u t κ z
  let ξ := pathPhaseBondTilt A width g
  let C := (phaseGibbsDomain (pathPhaseVertexMask n)).indicator
    (fun g' ↦ ENNReal.ofReal (Real.exp (-width*pathPhasePotentialBase A κ g'))) g
  let D (p : (Fin n → PhaseAngleCircle) × PathPhaseNoiseSample W n) :=
    ENNReal.ofReal (‖(pathPhaseRotatedSampleMatrix W u t z (g ∘ pathPhaseEdgeIndex)
      (g ∘ pathPhaseVertexIndex) (pathPhasePrefixUnit p.1) p.2).det‖^4)
  let O (θ : Fin n → PhaseAngleCircle) :=
    ENNReal.ofReal ((pathPhaseOverlap width a (R θ))^2)
  let S := phaseMultiplierWeightedSquare 9 (fun e ↦ ‖ξ e‖)
    (a 0*g (pathPhaseVertexIndex 0)) (fun e ↦ a e.succ*g (pathPhaseVertexIndex e.succ))
  let K := ENNReal.ofReal (pathPhaseOverlapMultiplierConstant*(pathPhaseOverlapEnvelope 9 M width a g)^2)
  have hS₀ : 0≤S := phaseMultiplierWeightedSquare_nonneg _ _ (fun _ ↦ norm_nonneg _) _ _
  have hS : width*S≤pathPhaseOverlapEnvelope 9 M width a g :=
    mul_phaseMultiplierWeightedSquare_le_overlapEnvelope 9 u t κ z hM₀ hW hM a g
  have hK : ENNReal.ofReal (pathPhaseOverlapMultiplierConstant*(width*S)^2)≤K := by
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hW hS₀) hS _)
      (sq_nonneg _)
  have hD : Measurable D :=
    ((continuous_pathPhaseRotatedSampleMatrix_prefix u t z (g ∘ pathPhaseEdgeIndex)
      (g ∘ pathPhaseVertexIndex)).matrix_det.norm.pow 4).measurable.ennreal_ofReal
  have hO : Measurable O := by
    have hR : Continuous R := continuous_pathPhasePrefixRotate.comp
      (continuous_id.prodMk continuous_const)
    exact (((continuous_pathPhaseOverlap width a).comp hR).pow 2).measurable.ennreal_ofReal
  have hF (θ : Fin n → PhaseAngleCircle) :
      F (R θ)=C*(phaseCircleTiltWeight ξ θ*(∫⁻ x, D (θ,x) ∂pathPhaseNoiseLaw W n σ)) :=
    pathPhaseAlignedGibbsWeight_prefix W σ u t z κ width g θ
  simp only [hF]
  exact lintegral_phaseNoiseAverage_le volume (pathPhaseNoiseLaw W n σ) D hD
    (phaseCircleTiltWeight ξ) O (measurable_phaseCircleTiltWeight ξ) hO C K
    (fun x ↦ (lintegral_pathPhaseRotatedSample_overlap_le u t hu ht z width a g ξ x).trans
      (mul_le_mul_of_nonneg_right hK zero_le))

end NHBandPoisson
