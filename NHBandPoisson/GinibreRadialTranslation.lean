module

public import NHBandPoisson.GinibreRadialTranslationRate

/-! Radial translation in the original positive-cone coordinates of Equation (11.13). -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal BigOperators ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "H" => HermitianMatrixCoordinates k

theorem integral_ginibreComplexRadialWeight_translateCone (w : ℝ) (n : ℕ)
    (φ : M → ℂ) (Ξ : M) (q : ℝ) :
    (∫ x in ginibreRadialCone k q, ginibreComplexRadialWeight w n (fun A ↦ φ (A-Ξ))
      (hermitianMatrixOfCoordinates x+(Ξ-q • (1:M)))) =
    Complex.exp (-(w:ℂ)*Ξ.trace) *
      ∫ x in ginibreRadialCone k 0, Complex.exp (-(w:ℂ)*(hermitianMatrixOfCoordinates x).trace) *
        (hermitianMatrixOfCoordinates x+Ξ).det^n * φ (hermitianMatrixOfCoordinates x) := by
  let A (x : H) := hermitianMatrixOfCoordinates x
  let B := q • (1:M)
  let d := hermitianMatrixReadout B
  let T : H ≃ᵐ H := MeasurableEquiv.addRight d
  have hB : B.IsHermitian := Matrix.isHermitian_one.smul (IsSelfAdjoint.all q)
  have hA (x : H) : A (T x)=A x+B := by
    have h := (hermitianMatrixOfCoordinatesLinear k).map_add x d
    change A (T x) = A x+A d at h
    rwa [show A d=B from hermitianMatrixOfCoordinates_readout _ hB] at h
  have hT : MeasurePreserving T volume volume :=
    (measurePreserving_add_right (volume : Measure (Fin k → ℝ)) d.1).prod
      (measurePreserving_add_right (volume : Measure (FlagLowerEntry k → ℂ)) d.2)
  have hDom : T ⁻¹' ginibreRadialCone k q = ginibreRadialCone k 0 := by
    ext x
    change (A (T x)-B).PosDef ↔ (A x-(0:ℝ) • (1:M)).PosDef
    rw [hA,add_sub_cancel_right,zero_smul,sub_zero]
  have hPres := hT.restrict_preimage (measurableSet_ginibreRadialCone k q)
  rw [hDom] at hPres
  rw [← hPres.integral_comp' (fun x : H ↦ ginibreComplexRadialWeight w n (fun A ↦ φ (A-Ξ))
    (A x+(Ξ-B))),← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x ↦ by
    have hX : A (T x)+(Ξ-B)=A x+Ξ := by rw [hA]; abel
    change ginibreComplexRadialWeight w n (fun A ↦ φ (A-Ξ)) (A (T x)+(Ξ-B)) = _
    rw [hX]
    unfold ginibreComplexRadialWeight
    simp only [add_sub_cancel_right,Matrix.trace_add,mul_add,Complex.exp_add]
    ring

/-- Equation (11.13), for an entire insertion with a uniform polynomial bound. -/
theorem exists_norm_ginibreRadialTranslation_le_exp (hk : 0 < k)
    (p : ℕ) {C qMax : ℝ} (hC : 0 ≤ C) (hqMax₀ : 0 ≤ qMax) (hqMax : qMax < 1) :
    ∃ b > 0, ∃ σ > 0, ∃ D > 0, ∀ (n : ℕ), 4*p ≤ k+n →
      ∀ (φ : M → ℂ), Differentiable ℂ φ → (∀ A, ‖φ A‖ ≤ C*(1+‖A‖)^p) →
      ∀ (q : ℝ), 0 ≤ q → q ≤ qMax → ∀ Ξ : M, ‖Ξ-q • (1:M)‖ ≤ b →
      let w : ℝ := ((k+n:ℕ):ℝ)
      ‖(ginibreScaledWishartDensityConstant w k n).toReal •
          (Complex.exp (-(w:ℂ)*Ξ.trace) *
            ∫ x in ginibreRadialCone k 0, Complex.exp (-(w:ℂ)*(hermitianMatrixOfCoordinates x).trace) *
              (hermitianMatrixOfCoordinates x+Ξ).det^n * φ (hermitianMatrixOfCoordinates x)) -
          ∫ A, φ (A-Ξ) ∂ginibreScaledWishartLaw w (k+n) k‖ ≤
        D*Real.exp (-σ*w) := by
  let C' := C*(2+qMax)^p
  have hC' : 0 ≤ C' := by positivity
  obtain ⟨b,hb,σ,hσ,D,hD,h⟩ :=
    exists_norm_ginibreNormalizedRadialTranslation_le_exp hk p hC' hqMax₀ hqMax
  refine ⟨min b 1,lt_min hb zero_lt_one,σ,hσ,D,hD,?_⟩
  intro n hp φ hφ hGrow q hq hq' Ξ hΞ
  let E := Ξ-q • (1:M)
  let w : ℝ := ((k+n:ℕ):ℝ)
  let P (A : M) := φ (A-Ξ)
  have hP : Differentiable ℂ P := hφ.comp (differentiable_id.fun_sub (differentiable_const _))
  have hNorm : ‖Ξ‖ ≤ 1+qMax := by
    let _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
    rw [show Ξ=E+q • (1:M) by unfold E; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg hq,norm_one,mul_one]
    exact add_le_add (hΞ.trans (min_le_right _ _)) hq'
  have hG (A : M) : ‖P A‖ ≤ C'*(1+‖A‖)^p := by
    have h1 : ‖A-Ξ‖ ≤ ‖A‖+(1+qMax) :=
      (norm_sub_le _ _).trans (add_le_add le_rfl hNorm)
    have h2 : 1+‖A-Ξ‖ ≤ (2+qMax)*(1+‖A‖) := by
      nlinarith only [h1,mul_nonneg (add_nonneg zero_le_one hqMax₀) (norm_nonneg A)]
    refine (hGrow _).trans ?_
    unfold C'
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 _) hC
  have hI := h n hp P hP hG q hq hq' E (hΞ.trans (min_le_left _ _))
  dsimp only [P,E] at hI
  rw [integral_ginibreComplexRadialWeight_translateCone] at hI
  exact hI

end NHBandPoisson
