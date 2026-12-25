module

public import PeriodicBands.ClearedExteriorFrameLoss

/-! # The actual cleared middle exterior loss and its original-law tail -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

def twoBlockFrameOrder (w : ℕ) : LinearOrder (Fin w ⊕ Fin w) :=
  LinearOrder.lift' (fun x : Fin w ⊕ Fin w => (toLex x : Fin w ⊕ₗ Fin w))
    (fun _ _ h => toLex.injective h)

def middleClearedExteriorLoss {w r : ℕ} (B C Z : Matrix (Fin w) (Fin w) ℂ) (z : ℂ)
    (P Q R S : Matrix (Fin w) (Fin r) ℂ) : ℝ :=
  letI := twoBlockFrameOrder w
  clearedExteriorFrameLoss B.det (freshMiddleTransfer B C Z z) (Matrix.fromRows P Q) (Matrix.fromRows R S)

theorem fresh_middle_adjoint_frame_gram_posDef {w r : ℕ}
    (B C Z : Matrix (Fin w) (Fin w) ℂ) (z : ℂ) (R S : Matrix (Fin w) (Fin r) ℂ)
    (hB : IsUnit B) (hC : IsUnit C) (hS : (S.conjTranspose * S).PosDef) :
    (((freshMiddleTransfer B C Z z).conjTranspose * Matrix.fromRows R S).conjTranspose *
      ((freshMiddleTransfer B C Z z).conjTranspose * Matrix.fromRows R S)).PosDef := by
  rw [fresh_middle_actual_adjoint_factor B C Z z R S hB hS]
  have hN := middle_polar_numerator_gram_posDef B C Z z R S hB hC hS
  have hH := transformed_frame_gram_posDef B S hB hS
  have hEL := (framePolarFactor_posDef _ hH).isUnit
  have h := hN.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hEL)
  simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using! h

theorem middle_cleared_exterior_loss_identity {w r : ℕ}
    (B C Z : Matrix (Fin w) (Fin w) ℂ) (z : ℂ)
    (P Q R S : Matrix (Fin w) (Fin r) ℂ)
    (hB : IsUnit B) (hC : IsUnit C) (hS : (S.conjTranspose * S).PosDef)
    (hOverlap : ((Matrix.fromRows R S).conjTranspose * freshMiddleTransfer B C Z z * Matrix.fromRows P Q).det ≠ 0) :
    middleClearedExteriorLoss B C Z z P Q R S = 2 * freshMiddleLogRatio B C Z z P Q R S := by
  letI := twoBlockFrameOrder w
  exact cleared_exterior_frame_loss_gram_identity _ _ _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hB).ne_zero
    (fresh_middle_adjoint_frame_gram_posDef B C Z z R S hB hC hS) hOverlap

theorem middle_cleared_exterior_loss_nonneg {w r : ℕ}
    (B C Z : Matrix (Fin w) (Fin w) ℂ) (z : ℂ)
    (P Q R S : Matrix (Fin w) (Fin r) ℂ)
    (hB : IsUnit B) (hC : IsUnit C)
    (hV : P.conjTranspose * P + Q.conjTranspose * Q = 1)
    (hS : (S.conjTranspose * S).PosDef)
    (hOverlap : ((Matrix.fromRows R S).conjTranspose * freshMiddleTransfer B C Z z * Matrix.fromRows P Q).det ≠ 0) :
    0 ≤ middleClearedExteriorLoss B C Z z P Q R S := by
  letI := twoBlockFrameOrder w
  have hStack : (Matrix.fromRows P Q).conjTranspose * Matrix.fromRows P Q = 1 := by
    rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows, hV]
  exact cleared_exterior_frame_loss_nonneg _ _ _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hB).ne_zero
    (fresh_middle_adjoint_frame_gram_posDef B C Z z R S hB hC hS) hStack hOverlap

theorem finite_family_original_middle_cleared_exterior_tail
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → RealEntryLaw)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) (A : ℕ) (hA : 0 < A) (radius : ℝ) :
    ∃ K C c : ℝ, 0 < K ∧ 0 < C ∧ 0 < c ∧ ∃ ρ : ℕ → ℝ,
      (∀ r, 0 ≤ ρ r) ∧ Tendsto ρ atTop (nhds 0) ∧
      ∀ᶠ r : ℕ in atTop, ∀ w : ℕ, w ≤ A * r →
        ∀ B Cpanel : Matrix (Fin w) (Fin w) ℂ, IsUnit B → IsUnit Cpanel →
        ∀ z : ℂ, ‖z‖ ≤ radius → ∀ P Q R S : Matrix (Fin w) (Fin r) ℂ,
        P.conjTranspose * P + Q.conjTranspose * Q = 1 →
        R.conjTranspose * R + S.conjTranspose * S = 1 →
        (Q.conjTranspose * Q).PosDef → (S.conjTranspose * S).PosDef →
        ∀ tags : Fin w → Fin w → F, ∀ θ : Fin w → Fin w → ℝ,
        (∀ i j, θ i j ∈ Set.Icc ell L) → ∀ q : ℕ, 0 < q →
        (Measure.pi (fun i => Measure.pi (fun j => (laws (tags i j)).law))).real
          {x | ((Matrix.fromRows R S).conjTranspose * freshMiddleTransfer B Cpanel
              (originalRectangularNoise θ x) z * Matrix.fromRows P Q).det = 0 ∨
            middleClearedExteriorLoss B Cpanel (originalRectangularNoise θ x) z P Q R S < 0 ∨
            K * q * middlePositiveEnergy B Cpanel (originalRectangularNoise θ x) Q S <
              middleClearedExteriorLoss B Cpanel (originalRectangularNoise θ x) z P Q R S} ≤
          min 1 (C * Real.exp (-c * q) + C * q * Real.sqrt ((1 + Real.log (r : ℝ)) / r) + ρ r) := by
  obtain ⟨K, C, c, hK, hC, hc, ρ, hρ, hρLimit, hTail⟩ :=
    finite_family_original_middle_log_ratio_tail laws hell hL A hA radius
  refine ⟨2 * K, C, c, by positivity, hC, hc, ρ, hρ, hρLimit, ?_⟩
  filter_upwards [hTail] with r hTail
  intro w hAspect B Cpanel hB hCpanel z hz P Q R S hV hW hQ hS tags θ hθ q hq
  have hNative := hTail w hAspect B Cpanel hB hCpanel z hz P Q R S hV hW hQ hS tags θ hθ q hq
  let μ := Measure.pi (fun i => Measure.pi (fun j => (laws (tags i j)).law))
  apply le_trans (measureReal_mono (μ := μ) (h₂ := measure_ne_top _ _) ?_) hNative
  intro x hx
  by_cases hOverlap : ((Matrix.fromRows R S).conjTranspose * freshMiddleTransfer B Cpanel
      (originalRectangularNoise θ x) z * Matrix.fromRows P Q).det = 0
  · exact Or.inl hOverlap
  · refine Or.inr ?_
    rcases hx with hZero | hNegative | hLarge
    · exact False.elim (hOverlap hZero)
    · exact False.elim ((not_lt_of_ge (middle_cleared_exterior_loss_nonneg B Cpanel _ z P Q R S hB hCpanel hV hS hOverlap)) hNegative)
    · have hIdentity := middle_cleared_exterior_loss_identity B Cpanel (originalRectangularNoise θ x) z P Q R S hB hCpanel hS hOverlap
      linarith

end PeriodicBands
