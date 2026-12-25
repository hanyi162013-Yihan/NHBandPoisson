module

public import PeriodicBands.OriginalScalarMiddleRatioTail

/-! # Cleared exterior comparison with the actual original scalar-row panels -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem finite_family_original_scalar_middle_cleared_exterior_tail
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → RealEntryLaw)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) (A : ℕ) (hA : 0 < A) (radius : ℝ) :
    ∃ K C c : ℝ, 0 < K ∧ 0 < C ∧ 0 < c ∧ ∃ ρ : ℕ → ℝ,
      (∀ r, 0 ≤ ρ r) ∧ Tendsto ρ atTop (nhds 0) ∧
      ∀ᶠ r : ℕ in atTop, ∀ w : ℕ, w ≤ A * r →
        ∀ z : ℂ, ‖z‖ ≤ radius → ∀ P Q R S : Matrix (Fin w) (Fin r) ℂ,
        P.conjTranspose * P + Q.conjTranspose * Q = 1 →
        R.conjTranspose * R + S.conjTranspose * S = 1 →
        (Q.conjTranspose * Q).PosDef → (S.conjTranspose * S).PosDef →
        ∀ tags : Fin w → Fin (2 * w + 1) → F, ∀ θ : Fin w → Fin (2 * w + 1) → ℝ,
        (∀ i j, θ i j ∈ Set.Icc ell L) →
        (∀ i, (laws (tags i ⟨0, by omega⟩)).law {0} = 0 ∧
          (laws (tags i ⟨2 * w, by omega⟩)).law {0} = 0) → ∀ q : ℕ, 0 < q →
        (Measure.pi (fun i => Measure.pi (fun j => (laws (tags i j)).law))).real
          {x | let a := originalRectangularNoise θ x
            let B := scalarMiddleRightPanel a
            let Cpanel := scalarMiddleLeftPanel a
            let Z := scalarMiddleSquare a
            ((Matrix.fromRows R S).conjTranspose * freshMiddleTransfer B Cpanel Z z * Matrix.fromRows P Q).det = 0 ∨
              middleClearedExteriorLoss B Cpanel Z z P Q R S < 0 ∨
              K * q * middlePositiveEnergy B Cpanel Z Q S < middleClearedExteriorLoss B Cpanel Z z P Q R S} ≤
          min 1 (C * Real.exp (-c * q) + C * q * Real.sqrt ((1 + Real.log (r : ℝ)) / r) + ρ r) := by
  obtain ⟨K, C, c, hK, hC, hc, ρ, hρ, hρLimit, hTail⟩ :=
    finite_family_original_scalar_middle_ratio_tail laws hell hL A hA radius
  refine ⟨2 * K, C, c, by positivity, hC, hc, ρ, hρ, hρLimit, ?_⟩
  filter_upwards [hTail] with r hTail
  intro w hAspect z hz P Q R S hV hW hQ hS tags θ hθ hNoAtom q hq
  have hBound := hTail w hAspect z hz P Q R S hV hW hQ hS tags θ hθ hNoAtom q hq
  let μ := Measure.pi (fun i => Measure.pi (fun j => (laws (tags i j)).law))
  apply le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) hBound
  have hθNonzero : ∀ i j, θ i j ≠ 0 := fun i j => (hell.trans_le (hθ i j).1).ne'
  filter_upwards [original_scalar_middle_panels_isUnit_ae (fun i j => laws (tags i j)) θ hθNonzero hNoAtom] with x hUnits
  intro hx
  let a := originalRectangularNoise θ x
  let B := scalarMiddleRightPanel a
  let Cpanel := scalarMiddleLeftPanel a
  let Z := scalarMiddleSquare a
  change ((Matrix.fromRows R S).conjTranspose * freshMiddleTransfer B Cpanel Z z * Matrix.fromRows P Q).det = 0 ∨
    middleClearedExteriorLoss B Cpanel Z z P Q R S < 0 ∨
    2 * K * q * middlePositiveEnergy B Cpanel Z Q S < middleClearedExteriorLoss B Cpanel Z z P Q R S at hx
  change ((Matrix.fromRows R S).conjTranspose * freshMiddleTransfer B Cpanel Z z * Matrix.fromRows P Q).det = 0 ∨
    K * q * middlePositiveEnergy B Cpanel Z Q S < freshMiddleLogRatio B Cpanel Z z P Q R S
  by_cases hOverlap : ((Matrix.fromRows R S).conjTranspose * freshMiddleTransfer B Cpanel Z z * Matrix.fromRows P Q).det = 0
  · exact Or.inl hOverlap
  · refine Or.inr ?_
    rcases hx with hZero | hNegative | hLarge
    · exact False.elim (hOverlap hZero)
    · exact False.elim ((not_lt_of_ge (middle_cleared_exterior_loss_nonneg B Cpanel Z z P Q R S hUnits.2 hUnits.1 hV hS hOverlap)) hNegative)
    · have hIdentity := middle_cleared_exterior_loss_identity B Cpanel Z z P Q R S hUnits.2 hUnits.1 hS hOverlap
      linarith

end PeriodicBands
