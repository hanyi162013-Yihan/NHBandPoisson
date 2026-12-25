module

public import PeriodicBands.FiniteFamilyDeterminantTail
public import PeriodicBands.ProductEventSections

/-! # Lemma C.7 after independent outside data are revealed

Both the weights and the deformation may depend measurably on the outside
data. The tested entries retain their original independent product law.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem graphLogVolume_measurable {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable (graphLogVolume : Matrix ι ι ℂ → ℝ) := by
  have hGram : Continuous (BernoulliLinearAlgebra.gramVolume : Matrix ι ι ℂ → ℝ) := by
    unfold BernoulliLinearAlgebra.gramVolume BernoulliLinearAlgebra.gramEnergy
    fun_prop
  exact Real.measurable_log.comp hGram.measurable

theorem finite_family_original_determinant_tail_with_outside
    {F Ω : Type*} [Fintype F] [Nonempty F] [MeasurableSpace Ω]
    (laws : F → RealEntryLaw) {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ r : ℕ → ℝ,
      (∀ w, 0 ≤ r w) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ᶠ w : ℕ in atTop, ∀ tags : ℕ → Fin w → F,
        ∀ μ : Measure Ω, ∀ _hμ : IsProbabilityMeasure μ,
        ∀ θ : Ω → ℕ → Fin w → ℝ, (∀ n j, Measurable (fun ω => θ ω n j)) →
        (∀ᵐ ω ∂μ, ∀ n j, θ ω n j ∈ Set.Icc ell L) →
        ∀ D : Ω → Matrix (Fin w) (Fin w) ℂ, (∀ i j, Measurable (fun ω => D ω i j)) →
        ∀ q : ℕ, 0 < q →
        (μ.prod (Measure.pi (fun i : Fin w => Measure.pi (fun j => (laws (tags i.val j)).law)))).real
          {z | ‖Matrix.det (fun i j : Fin w => ((θ z.1 i.val j * z.2 i j / Real.sqrt w : ℝ) : ℂ) + D z.1 i j)‖ <
            Real.exp (-C * q * ((w : ℝ) + graphLogVolume (D z.1)))} ≤
          min 1 (C * Real.exp (-c * q) + C * q * Real.sqrt ((1 + Real.log (w : ℝ)) / w) + r w) := by
  obtain ⟨C, c, hC, hc, r, hr, hrLimit, hTail⟩ := finite_family_original_determinant_lower_tail laws hell hL
  refine ⟨C, c, hC, hc, r, hr, hrLimit, ?_⟩
  filter_upwards [hTail] with w hTail
  intro tags μ hμ θ hθMeas hθ D hD q hq
  letI : IsProbabilityMeasure μ := hμ
  let ν := Measure.pi (fun i : Fin w => Measure.pi (fun j => (laws (tags i.val j)).law))
  let E : Set (Ω × (Fin w → Fin w → ℝ)) :=
    {z | ‖Matrix.det (fun i j : Fin w => ((θ z.1 i.val j * z.2 i j / Real.sqrt w : ℝ) : ℂ) + D z.1 i j)‖ <
      Real.exp (-C * q * ((w : ℝ) + graphLogVolume (D z.1)))}
  have hMatrix : Measurable (fun z : Ω × (Fin w → Fin w → ℝ) =>
      fun i j : Fin w => ((θ z.1 i.val j * z.2 i j / Real.sqrt w : ℝ) : ℂ) + D z.1 i j) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    have hX : Measurable (fun z : Ω × (Fin w → Fin w → ℝ) => z.2 i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)
    have hEntry : Measurable (fun z : Ω × (Fin w → Fin w → ℝ) =>
        θ z.1 i.val j * z.2 i j / Real.sqrt w) :=
      (((hθMeas i.val j).comp measurable_fst).mul hX).div_const (Real.sqrt w)
    exact (Complex.continuous_ofReal.measurable.comp hEntry).add ((hD i j).comp measurable_fst)
  have hDet : Measurable (fun z : Ω × (Fin w → Fin w → ℝ) =>
      ‖Matrix.det (fun i j : Fin w => ((θ z.1 i.val j * z.2 i j / Real.sqrt w : ℝ) : ℂ) + D z.1 i j)‖) := by
    have hCont : Continuous (fun A : Matrix (Fin w) (Fin w) ℂ => ‖A.det‖) := by fun_prop
    exact hCont.measurable.comp hMatrix
  have hDMap : Measurable D := Measurable.of_eval (fun i => Measurable.of_eval (hD i))
  have hVolume : Measurable (fun z : Ω × (Fin w → Fin w → ℝ) => graphLogVolume (D z.1)) :=
    graphLogVolume_measurable.comp (hDMap.comp measurable_fst)
  have hCutoff : Measurable (fun z : Ω × (Fin w → Fin w → ℝ) =>
      Real.exp (-C * q * ((w : ℝ) + graphLogVolume (D z.1)))) := by fun_prop
  have hE : MeasurableSet E := measurableSet_lt hDet hCutoff
  rw [product_event_real_eq_integral_sections μ ν hE]
  have hPoint : ∀ᵐ ω ∂μ, ν.real {x | (ω, x) ∈ E} ≤
      min 1 (C * Real.exp (-c * q) + C * q * Real.sqrt ((1 + Real.log (w : ℝ)) / w) + r w) := by
    filter_upwards [hθ] with ω hω
    exact hTail tags (θ ω) hω (D ω) q hq
  have h := integral_mono_ae (section_probability_integrable μ ν hE) (integrable_const _) hPoint
  simpa using h

end PeriodicBands
