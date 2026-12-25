module

public import PeriodicBands.OriginalTwoFrameDeterminantTail
public import PeriodicBands.PositiveTwoFrameCharts

/-! # Original-law fresh-square determinant tails with positive energy costs -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter
open scoped BigOperators Topology Matrix.Norms.Elementwise
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

theorem finite_family_original_positive_two_frame_tail
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → RealEntryLaw)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) (A : ℕ) (hA : 0 < A) :
    ∃ K C c : ℝ, 0 < K ∧ 0 < C ∧ 0 < c ∧ ∃ ρ : ℕ → ℝ,
      (∀ r, 0 ≤ ρ r) ∧ Tendsto ρ atTop (nhds 0) ∧
      ∀ᶠ r : ℕ in atTop, ∀ w : ℕ, w ≤ A * r →
        ∀ P Q : Matrix (Fin w) (Fin r) ℂ,
        P.conjTranspose * P = 1 → Q.conjTranspose * Q = 1 →
        ∃ I J : Fin r ↪o Fin w, IsUnit (P.submatrix I id) ∧ IsUnit (Q.submatrix J id) ∧
        ∀ tags : Fin w → Fin w → F, ∀ θ : Fin w → Fin w → ℝ,
        (∀ i j, θ i j ∈ Set.Icc ell L) → ∀ D : Matrix (Fin r) (Fin r) ℂ, ∀ q : ℕ, 0 < q →
        (Measure.pi (fun i => Measure.pi (fun j => (laws (tags i j)).law))).real
          {x | ‖(P.conjTranspose * originalRectangularNoise θ x * Q + D).det‖ <
            Real.exp (-K * q * ((w : ℝ) + graphLogVolume D +
              matrixFrobeniusSq (offTestedRectangle (originalRectangularNoise θ x) I J)))} ≤
          min 1 (C * Real.exp (-c * q) + C * q * Real.sqrt ((1 + Real.log (r : ℝ)) / r) + ρ r) := by
  obtain ⟨C, c, hC, hc, ρ, hρ, hρLimit, hTail⟩ :=
    finite_family_original_two_frame_determinant_tail laws hell hL A hA
  refine ⟨twoFrameDeterminantCost C, C, c, twoFrameDeterminantCost_pos hC.le,
    hC, hc, ρ, hρ, hρLimit, ?_⟩
  filter_upwards [hTail] with r hTail
  intro w hAspect P Q hP hQ
  obtain ⟨I, J, hI, hJ, hChart, hHeight⟩ := two_frame_uniform_positive_chart_budget P Q hP hQ
  refine ⟨I, J, hI, hJ, ?_⟩
  intro tags θ hθ D q hq
  have hrw : r ≤ w := by simpa only [Fintype.card_fin] using! Fintype.card_le_of_injective I I.injective
  have hrw' : (r : ℝ) ≤ w := by exact_mod_cast hrw
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hNative := hTail w w hAspect P Q I J hI hJ tags θ hθ D q hq
  let μ := Measure.pi (fun i => Measure.pi (fun j => (laws (tags i j)).law))
  apply le_trans (measureReal_mono (μ := μ) (h₂ := measure_ne_top _ _) ?_) hNative
  intro x hx
  have hEnergy : 0 ≤ matrixFrobeniusSq (offTestedRectangle (originalRectangularNoise θ x) I J) := by
    unfold matrixFrobeniusSq
    positivity
  have hCutoff := two_frame_positive_energy_cutoff hC.le hq' hrw' (Nat.cast_nonneg w)
    (graphLogVolume_nonneg D) hEnergy (hHeight D _) hChart
  exact hx.trans_le hCutoff

end PeriodicBands
