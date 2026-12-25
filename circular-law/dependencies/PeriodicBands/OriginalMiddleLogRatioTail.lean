module

public import PeriodicBands.MiddlePositiveEnergyCost

/-! # The original non-Gaussian middle-square logarithmic comparison -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

theorem finite_family_original_middle_log_ratio_tail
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
            K * q * middlePositiveEnergy B Cpanel (originalRectangularNoise θ x) Q S <
            freshMiddleLogRatio B Cpanel (originalRectangularNoise θ x) z P Q R S} ≤
          min 1 (C * Real.exp (-c * q) + C * q * Real.sqrt ((1 + Real.log (r : ℝ)) / r) + ρ r) := by
  obtain ⟨K₀, C, c, hK₀, hC, hc, ρ, hρ, hρLimit, hTail⟩ :=
    finite_family_original_positive_two_frame_tail laws hell hL A hA
  refine ⟨middleComparisonCoefficient K₀ radius, C, c,
    middleComparisonCoefficient_pos hK₀.le radius, hC, hc, ρ, hρ, hρLimit, ?_⟩
  filter_upwards [hTail] with r hTail
  intro w hAspect B Cpanel hB hCpanel z hz P Q R S hV hW hQ hS tags θ hθ q hq
  let L₀ := framePolarIsometry (B⁻¹.conjTranspose * S)
  let Q₀ := framePolarIsometry Q
  have hH := transformed_frame_gram_posDef B S hB hS
  have hLIso : L₀.conjTranspose * L₀ = 1 := framePolarIsometry_isometry _ hH
  have hQIso : Q₀.conjTranspose * Q₀ = 1 := framePolarIsometry_isometry Q hQ
  obtain ⟨I, J, _, _, hNative⟩ := hTail w hAspect L₀ Q₀ hLIso hQIso
  have hBound := hNative tags θ hθ (actualMiddlePolarShift B Cpanel z P Q R S) q hq
  let μ := Measure.pi (fun i => Measure.pi (fun j => (laws (tags i j)).law))
  apply le_trans (measureReal_mono (μ := μ) (h₂ := measure_ne_top _ _) ?_) hBound
  intro x hx
  by_contra hNot
  have hCutoff : Real.exp (-K₀ * q * ((w : ℝ) + graphLogVolume (actualMiddlePolarShift B Cpanel z P Q R S) +
      EllipticLaw.matrixFrobeniusSq (offTestedRectangle (originalRectangularNoise θ x) I J))) ≤
      ‖(actualMiddlePolarCompression B Cpanel (originalRectangularNoise θ x) z P Q R S).det‖ := by
    exact le_of_not_gt hNot
  have hGood := fresh_middle_log_ratio_positive_energy_bound B Cpanel (originalRectangularNoise θ x) z
    P Q R S hB hCpanel hV hW hQ hS I J hK₀.le hz q hq hCutoff
  rcases hx with hZero | hBad
  · have hEL := (framePolarFactor_posDef _ hH).isUnit
    have hEQ := (framePolarFactor_posDef Q hQ).isUnit
    have hELNorm : 0 < ‖(framePolarFactor (B⁻¹.conjTranspose * S)).det‖ :=
      norm_pos_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mp hEL).ne_zero
    have hEQNorm : 0 < ‖(framePolarFactor Q).det‖ :=
      norm_pos_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mp hEQ).ne_zero
    have hCompNorm := (Real.exp_pos _).trans_le hCutoff
    have hOverlap := fresh_middle_actual_overlap_determinant B Cpanel (originalRectangularNoise θ x) z P Q R S hB hQ hS
    have hPositive : 0 < ‖((Matrix.fromRows R S).conjTranspose * freshMiddleTransfer B Cpanel
        (originalRectangularNoise θ x) z * Matrix.fromRows P Q).det‖ := by
      rw [hOverlap]
      exact mul_pos (mul_pos hELNorm hCompNorm) hEQNorm
    rw [hZero, norm_zero] at hPositive
    exact (lt_irrefl 0) hPositive
  · exact (not_lt_of_ge hGood) hBad

end PeriodicBands
