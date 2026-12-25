module

public import PeriodicBands.HalfCappedPivotExposureData
public import PeriodicBands.ComplexHalfWidthRelativeInverseVolume
public import PeriodicBands.ComplexPivotExposureTail
public import PeriodicBands.PivotExposureMeasurability
public import PeriodicBands.RelativeSquareProbabilityAssembly

/-! # The relative square bound under the exact exposed/fresh product law -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Matrix EllipticLaw.Section4
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 8000000

theorem finite_family_complex_relative_square_product
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → CenteredUnitLaw)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) :
    ∃ C₀ C₁ K : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      ∀ tags : Fin N → Fin N → F, ∀ θ : Fin N → Fin N → ℂ,
      (∀ i j, ‖θ i j‖ ∈ Set.Icc ell L) → ∀ Q : Matrix (Fin N) (Fin N) ℂ,
      ∃ a : SquareMinorLabel N, a.1.val ≤ N / 2 ∧
      ∃ rows cols : (Fin a.1.val ⊕ Fin (N - a.1.val)) ≃ Fin N,
      let μ := complexPivotOutsideLaw (fun i j => laws (tags i j)) rows cols
      let ν := Measure.pi (fun i : Fin (N - a.1.val) => Measure.pi (fun j : Fin (N - a.1.val) =>
        (laws (tags (rows (Sum.inr i)) (cols (Sum.inr j)))).law))
      let A := fun z : PivotSquareOutside ℂ a.1.val (N - a.1.val) ×
          (Fin (N - a.1.val) → Fin (N - a.1.val) → ℂ) =>
        Q.submatrix rows cols + orderedComplexPivotNoise N (fun i j => θ (rows i) (cols j))
          (assemblePivotSquare z.1 z.2)
      (μ.prod ν).real {z | ¬IsUnit (A z) ∨ Real.log ‖(A z).det‖ <
        (1 - C₁ * (1 + Real.log N) / N) * graphLogVolume Q - C₀ * N} ≤
        L ^ 2 / (N : ℝ) ^ 3 + Real.exp (-(N : ℝ)) + K / Real.sqrt N + Real.exp (-(N : ℝ) / 2) := by
  have hellHalf : 0 < ell / 2 := by positivity
  obtain ⟨C₀, C₁, K, hC₀, hC₁, hK, hFresh⟩ :=
    finite_family_complex_half_width_relative_inverse_volume laws hellHalf hL
  let noise := (1 + Real.log (1 + L ^ 2)) / 2
  have hNoisePos : 0 < noise := by
    have hLog := Real.log_nonneg (show 1 ≤ 1 + L ^ 2 by nlinarith [sq_nonneg L])
    dsimp only [noise]
    linarith
  let total := 20 * Real.log 2 + Real.log 5 / 2 + 4 * noise + C₀
  have hTotal : 0 < total := by
    have hTwo := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    have hFive := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5)
    dsimp only [total]
    positivity
  refine ⟨total, C₁, K, hTotal, hC₁, hK, ?_⟩
  filter_upwards [hFresh, eventually_ge_atTop 2] with N hFresh hN
  intro tags θ hθ Q
  obtain ⟨a, hCap, rows, cols, hKUnit, hBudget, hFactor, hBalance, _, hExposure⟩ :=
    half_capped_pivot_exposure_data hN Q
  let r := a.1.val
  let s := N - a.1.val
  let Kp := squareMinorMatrix Q a
  let E := pivotSchurResidual Q a rows cols
  let X := pivotRightCorrection Q a cols
  let Y := pivotLeftCorrection Q a rows
  let μ := complexPivotOutsideLaw (fun i j => laws (tags i j)) rows cols
  let tagsF := fun i j : Fin s => tags (rows (Sum.inr i)) (cols (Sum.inr j))
  let ν := Measure.pi (fun i : Fin s => Measure.pi (fun j => (laws (tagsF i j)).law))
  let θO := fun i j : Fin r ⊕ Fin s => θ (rows i) (cols j)
  let θF := fun i j : Fin s => (freshVarianceRatio N s : ℂ) * θO (Sum.inr i) (Sum.inr j)
  let H := complexPivotExposedNoise N θO
  let Z := complexRectangularNoise θF
  let D := fun ω : PivotSquareOutside ℂ r s => E + pivotExposedCorrection Kp X Y (H ω)
  let Good := {ω : PivotSquareOutside ℂ r s | ‖H ω‖ ≤ (N : ℝ) ^ 2 ∧ graphLogVolume (H ω) ≤ noise * N}
  have hNPos : 0 < N := by omega
  have hsN : s ≤ N := by dsimp only [s]; omega
  have hHalf : N ≤ 2 * s := by dsimp only [s] at *; omega
  have hsPos : 0 < s := by omega
  have hDim : r + s = N := by dsimp only [r, s]; omega
  have hV : 0 ≤ graphLogVolume Q := graphLogVolume_nonneg Q
  have hθF : ∀ i j, ‖θF i j‖ ∈ Set.Icc (ell / 2) L :=
    complex_half_square_rescaled_weights hNPos hsN hHalf hell hL
      (fun i j => θO (Sum.inr i) (Sum.inr j)) (fun i j => hθ _ _)
  have hH : Measurable H := complex_pivot_exposed_noise_measurable N θO
  have hZ : Measurable Z := (complex_rectangular_noise_continuous θF).measurable
  have hD : Measurable D := measurable_const.add ((pivot_exposed_correction_measurable Kp X Y).comp hH)
  have hGood : MeasurableSet Good := by
    have h := pivot_exposure_good_measurableSet N (L ^ 2) H hH
    convert h using 1 <;> dsimp only [Good, noise] <;> congr 1 <;> ext ω <;> constructor <;>
      intro hω <;> exact ⟨hω.1, by nlinarith [hω.2]⟩
  have hNorm : ∀ ω ∈ Good, Real.log (1 + ‖D ω‖) ≤ 15 * Real.log N + 2 * graphLogVolume Q / N := by
    intro ω hω
    exact (hExposure (H ω) hω.1).2.2.2.2.2
  have hInv := hFresh s hsN hHalf (PivotSquareOutside ℂ r s) tagsF θF hθF μ inferInstance D hD
    (graphLogVolume Q) hV Good hGood hNorm
  have hθB : ∀ i j, ‖θ i j‖ ^ 2 ≤ L ^ 2 := by
    intro i j
    exact (sq_le_sq₀ (hell.le.trans (hθ i j).1) hL.le).mpr (hθ i j).2
  have hOutRaw := complex_pivot_exposure_combined_tail hNPos (fun i j => laws (tags i j)) rows cols θ
    (sq_nonneg L) hθB
  have hOutside : μ.real Goodᶜ ≤ L ^ 2 / (N : ℝ) ^ 3 + Real.exp (-(N : ℝ)) := by
    convert hOutRaw using 1
    congr 1
    ext ω
    have hScale : noise * N = (N : ℝ) * (1 + Real.log (1 + L ^ 2)) / 2 := by dsimp only [noise]; ring
    change (¬(‖H ω‖ ≤ (N : ℝ) ^ 2 ∧ graphLogVolume (H ω) ≤ noise * N)) ↔
      ((N : ℝ) ^ 2 < ‖H ω‖ ∨ (N : ℝ) * (1 + Real.log (1 + L ^ 2)) / 2 < graphLogVolume (H ω))
    simp only [not_and_or, not_le]
    rw [hScale]
  have hRow : ∀ i : Fin s, (∑ j, ‖θF i j‖ ^ 2 / s) ≤ L ^ 2 := by
    intro i
    have hsReal : (0 : ℝ) < s := Nat.cast_pos.mpr hsPos
    have hSquare : ∀ j, ‖θF i j‖ ^ 2 ≤ L ^ 2 := fun j =>
      (sq_le_sq₀ (by linarith [(hθF i j).1]) hL.le).mpr (hθF i j).2
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      div_le_div_of_nonneg_right (hSquare j) hsReal.le)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have hCancel : (s : ℝ) * (L ^ 2 / s) = L ^ 2 := by field_simp
    exact h.trans_eq hCancel
  have hNoiseRaw := complex_noise_graph_volume_exponential_tail (fun i j => laws (tagsF i j)) θF
    (sq_nonneg L) hRow
  change ν.real {x | (s : ℝ) * (1 + Real.log (1 + L ^ 2)) / 2 < rectangularGraphLogVolume (Z x)} ≤
    Real.exp (-(s : ℝ)) at hNoiseRaw
  simp only [rectangularGraphLogVolume_square_eq] at hNoiseRaw
  have hNoiseBound : ν.real {x | noise * N < graphLogVolume (Z x)} ≤ Real.exp (-(s : ℝ)) := by
    apply le_trans _ hNoiseRaw
    apply measureReal_mono (μ := ν) (h₂ := measure_ne_top _ _)
    intro x hx
    change (s : ℝ) * (1 + Real.log (1 + L ^ 2)) / 2 < graphLogVolume (Z x)
    have hsNReal : (s : ℝ) ≤ N := by exact_mod_cast hsN
    have hScale : noise * s = (s : ℝ) * (1 + Real.log (1 + L ^ 2)) / 2 := by dsimp only [noise]; ring
    rw [← hScale]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsNReal hNoisePos.le) hx
  have hBaseVolume : graphLogVolume (lowerBlockShear Y * Matrix.fromBlocks Kp 0 0 E * upperBlockShear X) =
      graphLogVolume Q := by rw [← hFactor, graph_log_volume_reindex_equivs]
  have hBalanceBase : graphLogVolume (lowerBlockShear Y * Matrix.fromBlocks Kp 0 0 E * upperBlockShear X) ≤
      Real.log ‖Kp.det‖ + graphLogVolume E + 5 * N * Real.log 2 := by rw [hBaseVolume]; exact hBalance
  have hSmall : ∀ ω ∈ Good, ‖Kp⁻¹ * (H ω).submatrix Sum.inl Sum.inl‖ ≤ 1 / 2 :=
    fun ω hω => (hExposure (H ω) hω.1).2.1
  have hCorrection : ∀ ω ∈ Good, graphLogVolume (pivotExposedCorrection Kp X Y (H ω)) ≤
      (3 * noise + 13 * Real.log 2) * N := by
    intro ω hω
    have h := (hExposure (H ω) hω.1).2.2.2.1
    nlinarith [hω.2]
  have hInvBase : (μ.prod ν).real {z | z.1 ∈ Good ∧
      (¬IsUnit (Z z.2 + (E + pivotExposedCorrection Kp X Y (H z.1))) ∨
        C₀ * N + C₁ * (1 + Real.log N) / N *
          graphLogVolume (lowerBlockShear Y * Matrix.fromBlocks Kp 0 0 E * upperBlockShear X) <
          graphLogVolume (Z z.2 + (E + pivotExposedCorrection Kp X Y (H z.1)))⁻¹)} ≤ K / Real.sqrt N := by
    simpa only [hBaseVolume] using hInv.trans (min_le_right _ _)
  have hAssembly := relative_square_probability_assembly μ ν hDim Kp E X Y H Z hZ Good hGood hKUnit
    hBalanceBase hSmall hCorrection hOutside hInvBase hNoiseBound
  have hCost : 7 * Real.log 2 + Real.log 5 / 2 + noise + (3 * noise + 13 * Real.log 2) + C₀ = total := by
    dsimp only [total]
    ring
  rw [hCost, hBaseVolume] at hAssembly
  refine ⟨a, hCap, rows, cols, ?_⟩
  have hMatrix (z : PivotSquareOutside ℂ r s × (Fin s → Fin s → ℂ)) :
      Q.submatrix rows cols + orderedComplexPivotNoise N θO (assemblePivotSquare z.1 z.2) =
      lowerBlockShear Y * Matrix.fromBlocks Kp 0 0 E * upperBlockShear X + H z.1 +
        Matrix.fromBlocks 0 0 0 (Z z.2) := by
    rw [complex_pivot_noise_fresh_square_decomposition hNPos hsPos θO z.1 z.2, hFactor]
    change _ + (H z.1 + Matrix.fromBlocks 0 0 0 (Z z.2)) = _
    abel
  have hSet : {z : PivotSquareOutside ℂ r s × (Fin s → Fin s → ℂ) |
      ¬IsUnit (Q.submatrix rows cols + orderedComplexPivotNoise N θO (assemblePivotSquare z.1 z.2)) ∨
        Real.log ‖(Q.submatrix rows cols + orderedComplexPivotNoise N θO (assemblePivotSquare z.1 z.2)).det‖ <
          (1 - C₁ * (1 + Real.log N) / N) * graphLogVolume Q - total * N} =
      {z | ¬IsUnit (lowerBlockShear Y * Matrix.fromBlocks Kp 0 0 E * upperBlockShear X + H z.1 +
          Matrix.fromBlocks 0 0 0 (Z z.2)) ∨
        Real.log ‖(lowerBlockShear Y * Matrix.fromBlocks Kp 0 0 E * upperBlockShear X + H z.1 +
          Matrix.fromBlocks 0 0 0 (Z z.2)).det‖ <
          (1 - C₁ * (1 + Real.log N) / N) * graphLogVolume Q - total * N} := by
    ext z
    simp only [Set.mem_setOf_eq]
    rw [hMatrix z]
  change (μ.prod ν).real {z | ¬IsUnit (Q.submatrix rows cols + orderedComplexPivotNoise N θO (assemblePivotSquare z.1 z.2)) ∨
      Real.log ‖(Q.submatrix rows cols + orderedComplexPivotNoise N θO (assemblePivotSquare z.1 z.2)).det‖ <
        (1 - C₁ * (1 + Real.log N) / N) * graphLogVolume Q - total * N} ≤ _
  rw [hSet]
  apply hAssembly.trans
  have hHalfReal : (N : ℝ) ≤ 2 * s := by exact_mod_cast hHalf
  exact add_le_add le_rfl (Real.exp_le_exp.mpr (by linarith))

end PeriodicBands
