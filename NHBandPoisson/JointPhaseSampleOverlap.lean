module

public import NHBandPoisson.JointPhaseRotatedBlockLaw
public import NHBandPoisson.JointPhaseOverlapCoefficient
public import NHBandPoisson.TiltedCircleFourthIntegral
public import NHBandPoisson.JointPhaseRotationMeasure

/-! For each transverse Gaussian sample separately, the phase integral
of the squared overlap obeys the degree-two multiplier bound. -/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal Matrix

namespace NHBandPoisson

variable {n W : ℕ}

noncomputable def pathPhaseOverlapMultiplierConstant : ℝ :=
  (phaseMultiplierConstant 4*phaseMultiplierConstant 3)^2

theorem lintegral_pathPhaseRotatedSample_overlap_le (u t : Fin (n+1) → ℝ)
    (hu : ∀ i, 0<u i) (ht : ∀ i, 0<t i) (z : ℂ) (width : ℝ)
    (a : Fin (n+1) → ℂ) (g : Fin (2*n+1) → ℂ) (ξ : Fin n → ℂ) (x : PathPhaseNoiseSample W n) :
    let T := phaseCircleTiltWeight ξ
    let S := phaseMultiplierWeightedSquare 9 (fun e ↦ ‖ξ e‖)
      (a 0*g (pathPhaseVertexIndex 0)) (fun e ↦ a e.succ*g (pathPhaseVertexIndex e.succ))
    let D (θ : Fin n → PhaseAngleCircle) := ENNReal.ofReal (‖(pathPhaseRotatedSampleMatrix W u t z
      (g ∘ pathPhaseEdgeIndex) (g ∘ pathPhaseVertexIndex) (pathPhasePrefixUnit θ) x).det‖^4)
    let O (θ : Fin n → PhaseAngleCircle) :=
      ENNReal.ofReal ((pathPhaseOverlap width a (pathPhaseRotateCoordinates (pathPhasePrefixUnit θ) g))^2)
    (∫⁻ θ, T θ*D θ*O θ)≤
      ENNReal.ofReal (pathPhaseOverlapMultiplierConstant*(width*S)^2)*(∫⁻ θ, T θ*D θ) := by
  intro T S D O
  let v₀ := a 0*g (pathPhaseVertexIndex 0)
  let v (e : Fin n) := a e.succ*g (pathPhaseVertexIndex e.succ)
  let P := phaseCirclePrefixMultiplier v₀ v
  obtain ⟨C,hC,h⟩ := exists_pathPhaseRotatedSampleMatrix_detLaurent (W := W) u t hu ht z
    (g ∘ pathPhaseEdgeIndex) (g ∘ pathPhaseVertexIndex)
  obtain ⟨c,hc⟩ := h x
  let Q := phaseCircleLaurentPolynomial c pathPhasePairExponent
  have hD (θ : Fin n → PhaseAngleCircle) : D θ=ENNReal.ofReal C*ENNReal.ofReal (‖Q θ‖^2) := by
    dsimp only [D,Q]
    rw [hc (pathPhasePrefixUnit θ) (nnnorm_pathPhasePrefixUnit θ) θ (pathPhaseRelative_prefixUnit θ),
      ENNReal.ofReal_mul hC.le]
  have hO (θ : Fin n → PhaseAngleCircle) : O θ=ENNReal.ofReal (width^2)*ENNReal.ofReal (‖P θ‖^4) := by
    simp only [O,pathPhaseOverlap,pathPhaseOverlapAmplitude_prefix,P,v₀,v,mul_pow,← pow_mul]
    rw [ENNReal.ofReal_mul (sq_nonneg width)]
  have hFirst : (∫⁻ θ, T θ*D θ*O θ)=
      (ENNReal.ofReal C*ENNReal.ofReal (width^2))*
        (∫⁻ θ, T θ*ENNReal.ofReal (‖P θ‖^4*‖Q θ‖^2)) := by
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    apply lintegral_congr
    intro θ
    rw [hD,hO,ENNReal.ofReal_mul (by positivity : 0≤‖P θ‖^4)]
    ring
  have hSecond : (∫⁻ θ, T θ*D θ)=ENNReal.ofReal C*(∫⁻ θ, T θ*ENNReal.ofReal (‖Q θ‖^2)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr (fun θ ↦ by rw [hD]; ring)
  have hB (r : Finset (Fin n) × Finset (Fin n)) (e : Fin n) :
      (0:ℤ)≤pathPhasePairExponent r e ∧ pathPhasePairExponent r e≤(0:ℤ)+2 :=
    pathPhasePairExponent_bounds r e
  have hI := lintegral_phaseCirclePrefix_fourth_le 2 ξ v₀ v c pathPhasePairExponent (fun _ ↦ 0) hB
  rw [hFirst,hSecond]
  refine (mul_le_mul_of_nonneg_left hI zero_le).trans_eq ?_
  rw [show pathPhaseOverlapMultiplierConstant*(width*S)^2=
      width^2*(pathPhaseOverlapMultiplierConstant*S^2) by ring,
    ENNReal.ofReal_mul (sq_nonneg width)]
  change (ENNReal.ofReal C*ENNReal.ofReal (width^2))*
      (ENNReal.ofReal (pathPhaseOverlapMultiplierConstant*S^2)*
        (∫⁻ θ, T θ*ENNReal.ofReal (‖Q θ‖^2)))=_
  ring

end NHBandPoisson
