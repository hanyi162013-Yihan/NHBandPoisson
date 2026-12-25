module

public import NHBandPoisson.JointPhaseProjectedEnergy
public import NHBandPoisson.GibbsCoordinateContraction

/-! The quadratic and radial terms in the phase potential after
eliminating the transverse Gaussian coordinates. -/

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius

namespace NHBandPoisson

variable {n : ℕ}

noncomputable def pathPhaseVertexPenalty (t : Fin n → ℝ) (κ : ℝ) (z : ℂ) (j : Fin n) : ℝ :=
  κ-3*‖z‖^2*t j/pathProfileWindow t j

noncomputable def pathPhaseQuadraticPotential (u t : Fin (n+1) → ℝ) (κ : ℝ) (z : ℂ)
    (y : Fin n → ℂ) (w : Fin (n+1) → ℂ) : ℝ :=
  3*‖pathAmplitudeExpansion u t y+z • pathAngleProjectedMatrix u w‖^2+
    ∑ j, pathPhaseVertexPenalty t κ z j*‖w j‖^2

theorem pathPhaseVertexPenalty_bounds (t : Fin n → ℝ) (ht : ∀ j, 0<t j)
    {W δ : ℝ} (hW : 0<W) (hWδ : 4/δ≤W) (hδ : 0<δ) (z : ℂ)
    (hRegular : ∀ j, 3*‖z‖^2*t j/pathProfileWindow t j≤1-δ) (j : Fin n) :
    δ/2≤pathPhaseVertexPenalty t (1-2/W) z j ∧
      pathPhaseVertexPenalty t (1-2/W) z j≤1 := by
  have h₀ : 2/W≤δ/2 := by
    have h := (div_le_iff₀ hδ).mp hWδ
    apply (div_le_iff₀ hW).mpr
    linarith
  have h₁ : 0≤3*‖z‖^2*t j/pathProfileWindow t j :=
    div_nonneg (mul_nonneg (by positivity) (ht j).le) (pathProfileWindow_pos ht j).le
  unfold pathPhaseVertexPenalty
  constructor <;> linarith [hRegular j,show 0≤2/W by positivity]

theorem pathPhaseQuadraticPotential_coercive (u t : Fin (n+1) → ℝ) (hu : ∀ i, 0<u i)
    (ht : ∀ i, 0<t i) {C K₀ K₁ κ : ℝ} (hK₀ : 0≤K₀)
    (hRight : ∀ e : Fin n, t e.succ/t e.castSucc≤C ∧ t e.castSucc/t e.succ≤C)
    {z : ℂ} (hz : ‖z‖≤1) (hPenalty : ∀ j, K₀≤pathPhaseVertexPenalty t κ z j ∧ pathPhaseVertexPenalty t κ z j≤K₁)
    (y : Fin n → ℂ) (w : Fin (n+1) → ℂ) :
    min (3/2) (K₀/3)*((∑ e, ‖y e‖^2)+(∑ j, ‖w j‖^2))≤
      pathPhaseQuadraticPotential u t κ z y w ∧
    pathPhaseQuadraticPotential u t κ z y w≤
      6*(1+4*C)*(∑ e, ‖y e‖^2)+(6+K₁)*(∑ j, ‖w j‖^2) := by
  let s := ∑ j, ‖w j‖^2
  let b := Real.sqrt s
  let P := pathAngleProjectedMatrix u w
  let vertex := ∑ j, pathPhaseVertexPenalty t κ z j*‖w j‖^2
  have hS : 0≤s := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hV₀ : K₀*b^2≤vertex := by
    rw [Real.sq_sqrt hS,Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_right (hPenalty j).1 (sq_nonneg _))
  have hV₁ : vertex≤K₁*b^2 := by
    rw [Real.sq_sqrt hS,Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_right (hPenalty j).2 (sq_nonneg _))
  have h := jointPathAmplitudeExpansion_quadratic_bounds u t hu ht hRight y P hz (Real.sqrt_nonneg s)
    (norm_pathAngleProjectedMatrix_le u hu w) hK₀ hV₀ hV₁
  change _≤3*‖pathAmplitudeExpansion u t y+z • P‖^2+vertex ∧
    3*‖pathAmplitudeExpansion u t y+z • P‖^2+vertex≤_
  dsimp only at h
  rw [Real.sq_sqrt hS] at h
  exact h

theorem pathPhasePotential_split_radial (u t : Fin (n+1) → ℝ) (hu : ∀ i, 0<u i)
    (w : Fin (n+1) → ℂ) (y : Fin n → ℂ) (z : ℂ) (κ : ℝ)
    (hSupp : ∀ i j, ¬OpenAdjacent i j → pathAmplitudeExpansion u t y i j=0)
    (hL : (fun i ↦ (Real.sqrt (u i):ℂ)) ᵥ*pathAmplitudeExpansion u t y=0) :
    3*(‖pathAmplitudeExpansion u t y+z • Matrix.diagonal w‖^2+‖z‖^2*
      (∑ j, (1-‖w j‖^2)*(u j/pathProfileWindow u j+t j/pathProfileWindow t j)))-
        κ*(∑ j, Real.log (1-‖w j‖^2)) =
      pathPhaseQuadraticPotential u t κ z y w+
        κ*(∑ j, phaseRadialRemainder (‖w j‖^2))+
        3*‖z‖^2*(∑ j, (u j/pathProfileWindow u j+t j/pathProfileWindow t j)) := by
  rw [pathPhaseGaussianEnergy_cancel_leftRatio u t hu w _ hSupp hL z]
  unfold pathPhaseQuadraticPotential pathPhaseVertexPenalty phaseRadialRemainder
  have hDiag : (∑ j, (κ-3*‖z‖^2*t j/pathProfileWindow t j)*‖w j‖^2)=
      κ*(∑ j, ‖w j‖^2)-3*‖z‖^2*(∑ j, (t j/pathProfileWindow t j)*‖w j‖^2) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  rw [hDiag]
  simp only [Finset.sum_sub_distrib,Finset.sum_neg_distrib]
  ring

end NHBandPoisson
