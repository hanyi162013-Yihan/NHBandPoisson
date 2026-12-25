module

public import NHBandPoisson.JointPhaseGroupGram
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Multiplication by any fixed set of vertex phases preserves Lebesgue
measure on all interleaved complex coordinates. -/

@[expose] public section

open MeasureTheory

namespace NHBandPoisson

variable {n : ℕ}

noncomputable def unitComplexMulIsometry (c : ℂ) (hc : ‖c‖=1) : ℂ≃ₗᵢ[ℝ]ℂ where
  toFun z := c*z
  invFun z := c⁻¹*z
  left_inv z := by
    have h : c≠0 := fun hz ↦ by simp [hz] at hc
    change c⁻¹*(c*z)=z
    rw [← mul_assoc,inv_mul_cancel₀ h,one_mul]
  right_inv z := by
    have h : c≠0 := fun hz ↦ by simp [hz] at hc
    change c*(c⁻¹*z)=z
    rw [← mul_assoc,mul_inv_cancel₀ h,one_mul]
  map_add' := mul_add c
  map_smul' r z := by
    simp only [RingHom.id_apply,Complex.real_smul]
    ring
  norm_map' z := by
    change ‖c*z‖=‖z‖
    rw [norm_mul,hc,one_mul]

theorem measurePreserving_pathPhaseRotateCoordinates (ε : Fin (n+1) → ℂ) (hε : ∀ j, ‖ε j‖=1) :
    MeasurePreserving (fun g : Fin (2*n+1) → ℂ ↦ pathPhaseRotateCoordinates ε g) := by
  change MeasurePreserving (pathPhaseRotateCoordinates ε)
    (Measure.pi fun _ ↦ (volume : Measure ℂ)) (Measure.pi fun _ ↦ (volume : Measure ℂ))
  unfold pathPhaseRotateCoordinates
  refine measurePreserving_pi _ _ (f := fun i z ↦ ε (pathPhaseCoordinateVertex i)*z) (fun i ↦ ?_)
  let e := unitComplexMulIsometry _ (hε (pathPhaseCoordinateVertex i))
  have h : (e : ℂ → ℂ)=(fun z ↦ ε (pathPhaseCoordinateVertex i)*z) := rfl
  rw [← h]
  exact e.measurePreserving

theorem continuous_pathPhasePrefixUnit (j : Fin (n+1)) :
    Continuous (fun θ : Fin n → PhaseAngleCircle ↦ pathPhasePrefixUnit θ j) := by
  unfold pathPhasePrefixUnit
  apply continuous_finsetProd
  intro e _
  by_cases h : e.val<j.val
  · simpa only [h,ite_true,Function.comp_def] using continuous_phaseOnAngle.comp (continuous_apply e)
  · simp only [h,ite_false]
    exact continuous_const

theorem continuous_pathPhasePrefixRotate :
    Continuous (fun p : (Fin n → PhaseAngleCircle) × (Fin (2*n+1) → ℂ) ↦
      pathPhaseRotateCoordinates (pathPhasePrefixUnit p.1) p.2) := by
  apply continuous_pi
  intro i
  exact ((continuous_pathPhasePrefixUnit (pathPhaseCoordinateVertex i)).comp continuous_fst).mul
    ((continuous_apply i).comp continuous_snd)

end NHBandPoisson
