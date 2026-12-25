module

public import NHBandPoisson.JointPhaseAmbientAveraging
public import NHBandPoisson.GibbsOverlapAveraging

/-! The conditional squared overlap estimate for the explicit aligned
density of Appendix E.2. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal Matrix

namespace NHBandPoisson

theorem exists_lintegral_alignedGibbs_overlap_le {δ C : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hC : 0≤C) :
    ∃ K : ℝ≥0∞, K≠⊤ ∧
    ∀ (n W : ℕ), 4/δ≤(W+2:ℝ) →
    ∀ (u t : Fin (n+1) → ℝ), (∀ j, 0<u j) → (∀ j, 0<t j) →
    ∀ z : ℂ, ‖z‖≤1 →
    (∀ e : Fin n, t e.succ/t e.castSucc≤C ∧ t e.castSucc/t e.succ≤C) →
    (∀ j, 3*‖z‖^2*t j/pathProfileWindow t j≤1-δ) →
    ∀ (σ : ℝ≥0) (a : Fin (n+1) → ℂ), (∑ j, ‖a j‖^2)=1 →
      let F := pathPhaseAlignedGibbsWeight W σ u t z (1-2/(W+2:ℝ)) (W+2:ℝ)
      (∫⁻ g, F g*ENNReal.ofReal ((pathPhaseOverlap (W+2:ℝ) a g)^2))≤K*(∫⁻ g, F g) := by
  obtain ⟨τ,hτ,K₀,hK₀,hLocal⟩ := exists_pathPhaseDetGibbs_localMoment hδ hδ' hC
  let M : ℝ := 5*(3*(1+4*C)+1)
  let B := ENNReal.ofReal ((1+3*M)^(2*9)*(((2*9+2:ℕ).factorial:ℝ)/τ^(2*9+2)*Real.exp τ))
  let P := ENNReal.ofReal pathPhaseOverlapMultiplierConstant
  have hM₀ : 0≤M := by dsimp [M]; positivity
  have hK : P*(B*(3*K₀))≠⊤ := by unfold P B; finiteness
  refine ⟨P*(B*(3*K₀)),hK,?_⟩
  intro n W hWidth u t hu ht z hz hRatio hRegular σ a ha
  let width : ℝ := W+2
  let κ : ℝ := 1-2/width
  let F := pathPhaseAlignedGibbsWeight W σ u t z κ width
  have hW : 0<width := by dsimp [width]; positivity
  have hP := pathPhaseVertexPenalty_bounds t ht hW hWidth hδ z hRegular
  have hRow : ∀ i, (∑ j, ‖pathPhaseGram u t κ z i j‖)≤M :=
    sum_norm_pathPhaseGram_row_le u t hu ht hC zero_le_one hRatio hz
      (fun j ↦ ⟨(show 0≤δ/2 by positivity).trans (hP j).1,(hP j).2⟩)
  have hF : Measurable F := measurable_pathPhaseAlignedGibbsWeight _ _ _ _ _ _ _
  let G (i : Fin (2*n+1)) (g : Fin (2*n+1) → ℂ) := width*‖g i‖^2
  have hGM (i : Fin (2*n+1)) : Measurable (G i) :=
    (continuous_const.mul ((continuous_apply i).norm.pow 2)).measurable
  have hG (i : Fin (2*n+1)) (g : Fin (2*n+1) → ℂ) : 0≤G i g :=
    mul_nonneg hW.le (sq_nonneg _)
  have hM (i : Fin (2*n+1)) : (∫⁻ g, F g*ENNReal.ofReal (Real.exp (τ*G i g)))≤K₀*(∫⁻ g, F g) := by
    simpa only [G,F,κ,width,pathPhaseAlignedGibbsWeight,pathPhaseAlignedDetPrefactor,mul_assoc] using hLocal n W hWidth u t hu ht z hz hRatio hRegular σ
      (Matrix.vecMulVec (pathPhaseAlignedAmplitude u) (pathPhaseAlignedAmplitude t)) i
  have hEnv := lintegral_sq_localOverlapEnvelope_le volume F hF G hG hGM
    (fun j ↦ ‖a j‖^2) (fun _ ↦ sq_nonneg _) ha pathPhaseLocalIndices 9 hM₀ hτ K₀ hM
  have hPhase := lintegral_pathPhaseOverlap_le_envelope W σ u t hu ht z κ hM₀ hW.le hRow a
  change (∫⁻ g, F g*ENNReal.ofReal ((pathPhaseOverlap width a g)^2))≤_
  refine hPhase.trans ((mul_le_mul_of_nonneg_left ?_ zero_le).trans_eq (mul_assoc _ _ _).symm)
  change (∫⁻ g, F g*ENNReal.ofReal ((pathPhaseOverlapEnvelope 9 M width a g)^2))≤
    (B*(3*K₀))*(∫⁻ g, F g)
  simpa only [pathPhaseOverlapEnvelope,pathPhaseLocalIndices,Matrix.cons_val_zero,G] using hEnv

end NHBandPoisson
