module

public import PeriodicBands.OriginalRectangleDeterminantTail
public import PeriodicBands.TwoFrameUniformCharts

/-! # Original-law determinant tails between fixed frames, with the same tested square -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter
open scoped BigOperators Topology Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

theorem finite_family_original_two_frame_determinant_tail
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → RealEntryLaw)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) (A : ℕ) (hA : 0 < A) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ ρ : ℕ → ℝ,
      (∀ r, 0 ≤ ρ r) ∧ Tendsto ρ atTop (nhds 0) ∧
      ∀ᶠ r : ℕ in atTop, ∀ n m : ℕ, m ≤ A * r →
        ∀ P : Matrix (Fin n) (Fin r) ℂ, ∀ Q : Matrix (Fin m) (Fin r) ℂ,
        ∀ I : Fin r ↪o Fin n, ∀ J : Fin r ↪o Fin m,
        IsUnit (P.submatrix I id) → IsUnit (Q.submatrix J id) →
        ∀ tags : Fin n → Fin m → F, ∀ θ : Fin n → Fin m → ℝ,
        (∀ i j, θ i j ∈ Set.Icc ell L) → ∀ D : Matrix (Fin r) (Fin r) ℂ, ∀ q : ℕ, 0 < q →
        (Measure.pi (fun i => Measure.pi (fun j => (laws (tags i j)).law))).real
          {x | ‖(P.conjTranspose * originalRectangularNoise θ x * Q + D).det‖ <
            ‖(P.submatrix I id).det‖ * ‖(Q.submatrix J id).det‖ *
              Real.exp (-C * q * ((r : ℝ) + graphLogVolume (twoFrameFreshDeformation P Q D
                (offTestedRectangle (originalRectangularNoise θ x) I J) I J)))} ≤
          min 1 (C * Real.exp (-c * q) + C * q * Real.sqrt ((1 + Real.log (r : ℝ)) / r) + ρ r) := by
  obtain ⟨C, c, hC, hc, ρ, hρ, hρLimit, hTail⟩ := finite_family_original_selected_rectangle_tail laws hell hL A hA
  refine ⟨C, c, hC, hc, ρ, hρ, hρLimit, ?_⟩
  filter_upwards [hTail] with r hTail
  intro n m hAspect P Q I J hP hQ tags θ hθ D q hq
  let DP := fun outside : TestedRectangleOutside ℝ n m r => twoFrameFreshDeformation P Q D
    (originalRectangularNoise θ (assembleTestedRectangle I J outside 0)) I J
  have hDP : Measurable DP := two_frame_original_outside_deformation_measurable P Q D θ I J
  have hReadout (x : Fin n → Fin m → ℝ) : DP (splitTestedRectangle I J x).1 =
      twoFrameFreshDeformation P Q D (offTestedRectangle (originalRectangularNoise θ x) I J) I J := by
    dsimp only [DP]
    rw [← original_noise_off_rectangle_readout θ x I J]
  have hSelected := hTail n m hAspect I J tags θ hθ DP hDP q hq
  let μ := Measure.pi (fun i => Measure.pi (fun j => (laws (tags i j)).law))
  let E₀ : Set (Fin n → Fin m → ℝ) :=
    {x | ‖(P.conjTranspose * originalRectangularNoise θ x * Q + D).det‖ <
      ‖(P.submatrix I id).det‖ * ‖(Q.submatrix J id).det‖ *
        Real.exp (-C * q * ((r : ℝ) + graphLogVolume (twoFrameFreshDeformation P Q D
          (offTestedRectangle (originalRectangularNoise θ x) I J) I J)))}
  let E₁ : Set (Fin n → Fin m → ℝ) :=
    {x | ‖((originalRectangularNoise θ x).submatrix I J + DP (splitTestedRectangle I J x).1).det‖ <
      Real.exp (-C * q * ((r : ℝ) + graphLogVolume (DP (splitTestedRectangle I J x).1)))}
  have hMinorP : 0 < ‖(P.submatrix I id).det‖ :=
    norm_pos_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mp hP).ne_zero
  have hMinorQ : 0 < ‖(Q.submatrix J id).det‖ :=
    norm_pos_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mp hQ).ne_zero
  have hSub : E₀ ⊆ E₁ := by
    intro x hx
    have hFactor : ‖(P.conjTranspose * originalRectangularNoise θ x * Q + D).det‖ =
        (‖(P.submatrix I id).det‖ * ‖(Q.submatrix J id).det‖) *
          ‖((originalRectangularNoise θ x).submatrix I J + DP (splitTestedRectangle I J x).1).det‖ := by
      rw [hReadout, two_frame_fresh_rectangle_determinant_norm P Q D _ I J hP hQ]
      ring
    change ‖(P.conjTranspose * originalRectangularNoise θ x * Q + D).det‖ <
      (‖(P.submatrix I id).det‖ * ‖(Q.submatrix J id).det‖) *
        Real.exp (-C * q * ((r : ℝ) + graphLogVolume (twoFrameFreshDeformation P Q D
          (offTestedRectangle (originalRectangularNoise θ x) I J) I J))) at hx
    rw [← hReadout x, hFactor] at hx
    exact (mul_lt_mul_iff_right₀ (mul_pos hMinorP hMinorQ)).mp hx
  exact (measureReal_mono (μ := μ) (h₂ := measure_ne_top _ _) hSub).trans hSelected

end PeriodicBands
