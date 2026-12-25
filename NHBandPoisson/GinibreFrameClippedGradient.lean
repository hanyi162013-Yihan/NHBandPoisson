module

public import NHBandPoisson.GinibreFrameClippedTilt
public import NHBandPoisson.GinibreClippedLocalRemainder

/-! The derivative of the actual clipped positive-frame remainder is
quadratic uniformly in the bulk parameter. -/

@[expose] public noncomputable section

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => Fin 2 × GinibreHermitianComponent (k+1)
local notation "E" => EuclideanSpace ℝ I

set_option maxHeartbeats 3500000 in
theorem exists_ginibreFrameCoordinateClippedGradient :
    ∃ ε₀ C : ℝ, 0<ε₀ ∧ 0<C ∧
      ∀ {q ε : ℝ}, 0≤q → q≤1 → 0<ε → ε≤ε₀ →
        let F := ginibreFrameCoordinateRemainder (k:=k) q ∘ ginibreEuclideanClip ε
        ContDiff ℝ 1 F ∧ ∀ x : E, ‖fderiv ℝ F x‖≤C*‖ginibreEuclideanClip ε x‖^2 := by
  obtain ⟨C₀,r₀,hC₀,hr₀,_,h₀⟩ := exists_ginibreClippedLocalRemainder
    (contDiffAt_ginibreFrameCoordinateRemainder (k:=k) 0)
    (isBigO_ginibreFrameCoordinateRemainder (by norm_num) (by norm_num))
  obtain ⟨C₁,r₁,hC₁,hr₁,_,h₁⟩ := exists_ginibreClippedLocalRemainder
    (contDiffAt_ginibreFrameCoordinateRemainder (k:=k) 1)
    (isBigO_ginibreFrameCoordinateRemainder (by norm_num) (by norm_num))
  let d := Real.sqrt (Fintype.card I:ℝ)
  let r := min r₀ r₁
  let ε₀ := r/(4*(1+d))
  have hr : 0<r := lt_min hr₀ hr₁
  have hd : 0≤d := Real.sqrt_nonneg _
  have hε₀ : 0<ε₀ := by unfold ε₀; positivity
  let C := max C₀ C₁
  refine ⟨ε₀,C,hε₀,hC₀.trans_le (le_max_left _ _),?_⟩
  intro q ε hq hq' hε hSmall F
  have hE : 2*ε*d<r := by
    have h := mul_le_mul_of_nonneg_left hSmall (show 0≤2*d by positivity)
    have hR : 2*d*ε₀<r := by
      unfold ε₀
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ (by positivity : 0<4*(1+d))).mpr
      nlinarith only [hr,mul_nonneg hr.le hd]
    linarith only [h,hR]
  let F₀ := ginibreFrameCoordinateRemainder (k:=k) 0 ∘ ginibreEuclideanClip ε
  let F₁ := ginibreFrameCoordinateRemainder (k:=k) 1 ∘ ginibreEuclideanClip ε
  have he : F = (1-q) • F₀ + q • F₁ := by
    funext x
    exact ginibreFrameCoordinateRemainder_eq_affine q (ginibreEuclideanClip ε x)
  have hF₀ := h₀ hε (hE.trans_le (min_le_left _ _))
  have hF₁ := h₁ hε (hE.trans_le (min_le_right _ _))
  have hD₀ : ContDiff ℝ 1 F₀ := hF₀.1
  have hD₁ : ContDiff ℝ 1 F₁ := hF₁.1
  have hQ : 0≤1-q := sub_nonneg.mpr hq'
  rw [he]
  refine ⟨(hD₀.const_smul (1-q)).add (hD₁.const_smul q),fun x ↦ ?_⟩
  have hDif₀ : DifferentiableAt ℝ F₀ x := hD₀.differentiable (by norm_num) x
  have hDif₁ : DifferentiableAt ℝ F₁ x := hD₁.differentiable (by norm_num) x
  rw [fderiv_add (hDif₀.const_smul _) (hDif₁.const_smul _),
    fderiv_const_smul hDif₀,fderiv_const_smul hDif₁]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hQ,Real.norm_of_nonneg hq]
  have hA : ‖fderiv ℝ F₀ x‖≤C*‖ginibreEuclideanClip ε x‖^2 :=
    (hF₀.2.2.2 x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hB : ‖fderiv ℝ F₁ x‖≤C*‖ginibreEuclideanClip ε x‖^2 :=
    (hF₁.2.2.2 x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  exact (add_le_add (mul_le_mul_of_nonneg_left hA hQ)
    (mul_le_mul_of_nonneg_left hB hq)).trans_eq (by ring)

end NHBandPoisson
