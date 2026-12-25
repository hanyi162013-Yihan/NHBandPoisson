module

public import PeriodicBands.OriginalTwoFrameNoise
public import PeriodicBands.FiniteSquareDeterminantTail
public import PeriodicBands.ConditionalDeterminantTail

/-! # C.7 on a fresh selected rectangle of the actual original array

The tested square retains its prescribed original law after every outside
entry has been revealed. The deformation is any measurable function of those
outside entries. Physical and square normalizations are related exactly.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter
open scoped BigOperators Topology Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

theorem finite_family_original_selected_rectangle_tail
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → RealEntryLaw)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) (A : ℕ) (hA : 0 < A) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ ρ : ℕ → ℝ,
      (∀ r, 0 ≤ ρ r) ∧ Tendsto ρ atTop (nhds 0) ∧
      ∀ᶠ r : ℕ in atTop, ∀ n m : ℕ, m ≤ A * r →
        ∀ I : Fin r ↪o Fin n, ∀ J : Fin r ↪o Fin m,
        ∀ tags : Fin n → Fin m → F, ∀ θ : Fin n → Fin m → ℝ,
        (∀ i j, θ i j ∈ Set.Icc ell L) →
        ∀ D : TestedRectangleOutside ℝ n m r → Matrix (Fin r) (Fin r) ℂ, Measurable D →
        ∀ q : ℕ, 0 < q →
        (Measure.pi (fun i => Measure.pi (fun j => (laws (tags i j)).law))).real
          {x | ‖((originalRectangularNoise θ x).submatrix I J + D (splitTestedRectangle I J x).1).det‖ <
            Real.exp (-C * q * ((r : ℝ) + graphLogVolume (D (splitTestedRectangle I J x).1)))} ≤
          min 1 (C * Real.exp (-c * q) + C * q * Real.sqrt ((1 + Real.log (r : ℝ)) / r) + ρ r) := by
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  obtain ⟨C, c, hC, hc, ρ, hρ, hρLimit, hTail⟩ := finite_family_original_finite_square_tail laws
    (div_pos hell (Real.sqrt_pos.mpr hAR)) hL
  refine ⟨C, c, hC, hc, ρ, hρ, hρLimit, ?_⟩
  filter_upwards [hTail, eventually_ge_atTop 1] with r hTail hr
  intro n m hAspect I J tags θ hθ D hD q hq
  have hrPos : 0 < r := by omega
  have hrm : r ≤ m := by simpa only [Fintype.card_fin] using! Fintype.card_le_of_injective J J.injective
  have hmPos : 0 < m := hrPos.trans_le hrm
  let θ' := ambientSquareWeights m r (fun i j => θ (I i) (J j))
  have hθ' : ∀ i j, θ' i j ∈ Set.Icc (ell / Real.sqrt (A : ℝ)) L :=
    ambient_square_weight_bounds hA hrPos hmPos hrm hAspect hell hL _ (fun i j => hθ (I i) (J j))
  let μ := Measure.pi (fun i => Measure.pi (fun j => (laws (tags i j)).law))
  let μC := Measure.pi (fun i : Fin n => Measure.pi (fun j : Fin (m - r) => (laws (tags i (untestedColumnEmbedding J j))).law))
  let μR := Measure.pi (fun i : Fin (n - r) => Measure.pi (fun j : Fin r => (laws (tags (untestedColumnEmbedding I i) (J j))).law))
  let μO := μC.prod μR
  let μF := Measure.pi (fun i : Fin r => Measure.pi (fun j : Fin r => (laws (tags (I i) (J j))).law))
  let p := min 1 (C * Real.exp (-c * q) + C * q * Real.sqrt ((1 + Real.log (r : ℝ)) / r) + ρ r)
  let E : Set (TestedRectangleOutside ℝ n m r × (Fin r → Fin r → ℝ)) :=
    {z | ‖(originalRectangularNoise θ' z.2 + D z.1).det‖ < Real.exp (-C * q * ((r : ℝ) + graphLogVolume (D z.1)))}
  have hMatrix : Measurable (fun z : TestedRectangleOutside ℝ n m r × (Fin r → Fin r → ℝ) =>
      originalRectangularNoise θ' z.2 + D z.1) :=
    ((originalRectangularNoise_continuous θ').measurable.comp measurable_snd).add (hD.comp measurable_fst)
  have hNorm : Measurable (fun z : TestedRectangleOutside ℝ n m r × (Fin r → Fin r → ℝ) =>
      ‖(originalRectangularNoise θ' z.2 + D z.1).det‖) :=
    (by fun_prop : Continuous (fun M : Matrix (Fin r) (Fin r) ℂ => ‖M.det‖)).measurable.comp hMatrix
  have hVolume : Measurable (fun z : TestedRectangleOutside ℝ n m r × (Fin r → Fin r → ℝ) =>
      graphLogVolume (D z.1)) := graphLogVolume_measurable.comp (hD.comp measurable_fst)
  have hCut : Measurable (fun z : TestedRectangleOutside ℝ n m r × (Fin r → Fin r → ℝ) =>
      Real.exp (-C * q * ((r : ℝ) + graphLogVolume (D z.1)))) := by fun_prop
  have hE : MeasurableSet E := measurableSet_lt hNorm hCut
  have hMP := splitTestedRectangle_measurePreserving (fun i j => (laws (tags i j)).law) I J
  have hEq := congrArg ENNReal.toReal (hMP.measure_preimage hE.nullMeasurableSet)
  change μ.real (splitTestedRectangle I J ⁻¹' E) = (μO.prod μF).real E at hEq
  have hSet : splitTestedRectangle I J ⁻¹' E =
      {x | ‖((originalRectangularNoise θ x).submatrix I J + D (splitTestedRectangle I J x).1).det‖ <
        Real.exp (-C * q * ((r : ℝ) + graphLogVolume (D (splitTestedRectangle I J x).1)))} := by
    ext x
    change ‖(originalRectangularNoise θ' (splitTestedRectangle I J x).2 + D (splitTestedRectangle I J x).1).det‖ < _ ↔ _
    simp only [Set.mem_setOf_eq]
    rw [original_noise_tested_rectangle_normalization hmPos hrPos θ x I J]
    rfl
  rw [hSet] at hEq
  have hBound : (μO.prod μF).real E ≤ p := by
    rw [product_event_real_eq_integral_sections μO μF hE]
    have hPoint : ∀ outside : TestedRectangleOutside ℝ n m r, μF.real {x | (outside, x) ∈ E} ≤ p := by
      intro outside
      exact hTail (fun i j => tags (I i) (J j)) θ' hθ' (D outside) q hq
    have h := integral_mono_ae (section_probability_integrable μO μF hE) (integrable_const p) (ae_of_all μO hPoint)
    simpa only [integral_const, probReal_univ, one_smul] using! h
  exact hEq.trans_le hBound

end PeriodicBands
