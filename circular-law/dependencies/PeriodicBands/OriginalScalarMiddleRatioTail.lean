module

public import PeriodicBands.ScalarMiddleOutsideHistory

/-! # The actual original scalar-row labels satisfy the middle comparison -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

theorem finite_family_original_scalar_middle_ratio_tail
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
              K * q * middlePositiveEnergy B Cpanel Z Q S < freshMiddleLogRatio B Cpanel Z z P Q R S} ≤
          min 1 (C * Real.exp (-c * q) + C * q * Real.sqrt ((1 + Real.log (r : ℝ)) / r) + ρ r) := by
  obtain ⟨K, C, c, hK, hC, hc, ρ, hρ, hρLimit, hTail⟩ :=
    finite_family_original_middle_log_ratio_tail laws (div_pos hell (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))) hL A hA radius
  refine ⟨K, C, c, hK, hC, hc, ρ, hρ, hρLimit, ?_⟩
  filter_upwards [hTail, eventually_ge_atTop 1] with r hTail hr
  intro w hAspect z hz P Q R S hV hW hQ hS tags θ hθ hNoAtom q hq
  have hrw := frame_polar_dimension_le Q hQ
  have hw : 0 < w := by omega
  let cRow := scalarMiddleSquareColumns w
  let μ := Measure.pi (fun i => Measure.pi (fun j => (laws (tags i j)).law))
  let μO := Measure.pi (fun i => Measure.pi (fun j => (laws (tags i (untestedColumnEmbedding (cRow i) j))).law))
  let μF := Measure.pi (fun i => Measure.pi (fun j => (laws (tags i (cRow i j))).law))
  let θ' := ambientSquareWeights (2 * w + 1) w (fun i j => θ i (cRow i j))
  let B := fun outside : Fin w → Fin (2 * w + 1 - w) → ℝ => scalarMiddleRightPanel (originalRectangularNoise θ
    (assembleRowwiseTestedColumns cRow outside 0))
  let Cpanel := fun outside : Fin w → Fin (2 * w + 1 - w) → ℝ => scalarMiddleLeftPanel (originalRectangularNoise θ
    (assembleRowwiseTestedColumns cRow outside 0))
  let E : Set ((Fin w → Fin (2 * w + 1 - w) → ℝ) × (Fin w → Fin w → ℝ)) :=
    {p | ((Matrix.fromRows R S).conjTranspose * freshMiddleTransfer (B p.1) (Cpanel p.1)
        (originalRectangularNoise θ' p.2) z * Matrix.fromRows P Q).det = 0 ∨
      K * q * middlePositiveEnergy (B p.1) (Cpanel p.1) (originalRectangularNoise θ' p.2) Q S <
        freshMiddleLogRatio (B p.1) (Cpanel p.1) (originalRectangularNoise θ' p.2) z P Q R S}
  have hMeas := scalar_middle_original_outside_panels_measurable θ
  have hNoise : Measurable (fun p : (Fin w → Fin (2 * w + 1 - w) → ℝ) × (Fin w → Fin w → ℝ) =>
      originalRectangularNoise θ' p.2) := (originalRectangularNoise_continuous θ').measurable.comp measurable_snd
  have hOverlap := freshMiddleOverlap_measurable _ _ _ (fun _ => z) (fun _ => P) (fun _ => Q) (fun _ => R) (fun _ => S) (hMeas.2.comp measurable_fst)
    (hMeas.1.comp measurable_fst) hNoise measurable_const measurable_const measurable_const measurable_const measurable_const
  have hEnergy := middlePositiveEnergy_measurable _ _ _ (fun _ => Q) (fun _ => S) (hMeas.2.comp measurable_fst)
    (hMeas.1.comp measurable_fst) hNoise measurable_const measurable_const
  have hRatio := freshMiddleLogRatio_measurable _ _ _ (fun _ => z) (fun _ => P) (fun _ => Q) (fun _ => R) (fun _ => S) (hMeas.2.comp measurable_fst)
    (hMeas.1.comp measurable_fst) hNoise measurable_const measurable_const measurable_const measurable_const measurable_const
  have hE : MeasurableSet E := (measurableSet_eq_fun hOverlap measurable_const).union
    (measurableSet_lt (hEnergy.const_mul (K * q)) hRatio)
  have hMP := scalar_middle_original_label_split laws tags
  have hEq := congrArg ENNReal.toReal (hMP.measure_preimage hE.nullMeasurableSet)
  change μ.real (splitRowwiseTestedColumns cRow ⁻¹' E) = (μO.prod μF).real E at hEq
  have hSet : splitRowwiseTestedColumns cRow ⁻¹' E =
      {x | let a := originalRectangularNoise θ x
        let B := scalarMiddleRightPanel a
        let Cpanel := scalarMiddleLeftPanel a
        let Z := scalarMiddleSquare a
        ((Matrix.fromRows R S).conjTranspose * freshMiddleTransfer B Cpanel Z z * Matrix.fromRows P Q).det = 0 ∨
          K * q * middlePositiveEnergy B Cpanel Z Q S < freshMiddleLogRatio B Cpanel Z z P Q R S} := by
    ext x
    have hReadout := scalar_middle_original_panels_outside_readout θ x
    have hZ := scalar_middle_original_square_normalization hw θ x
    change (splitRowwiseTestedColumns cRow x ∈ E) ↔ _
    dsimp only [E, B, Cpanel]
    simp only [Set.mem_setOf_eq]
    rw [← hReadout.1, ← hReadout.2, ← hZ]
  rw [hSet] at hEq
  apply hEq.trans_le
  rw [product_event_real_eq_integral_sections μO μF hE]
  have hθNonzero : ∀ i j, θ i j ≠ 0 := fun i j => (hell.trans_le (hθ i j).1).ne'
  have hUnits := original_scalar_middle_outside_panels_isUnit_ae (fun i j => laws (tags i j)) θ hθNonzero hNoAtom
  have hθ' := scalar_middle_original_square_weight_bounds hw hell hL θ hθ
  have hPoint : ∀ᵐ outside ∂μO, μF.real {x | (outside, x) ∈ E} ≤
      min 1 (C * Real.exp (-c * q) + C * q * Real.sqrt ((1 + Real.log (r : ℝ)) / r) + ρ r) := by
    filter_upwards [hUnits] with outside hOutside
    exact hTail w hAspect (B outside) (Cpanel outside) hOutside.2 hOutside.1 z hz P Q R S hV hW hQ hS
      (fun i j => tags i (cRow i j)) θ' hθ' q hq
  have h := integral_mono_ae (section_probability_integrable μO μF hE) (integrable_const _) hPoint
  simpa only [integral_const, probReal_univ, one_smul] using! h

end PeriodicBands
