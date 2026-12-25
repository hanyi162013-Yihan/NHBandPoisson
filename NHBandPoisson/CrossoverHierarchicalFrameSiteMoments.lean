module

public import NHBandPoisson.CrossoverFrameSitePowerSum
public import NHBandPoisson.GinibreFrameHierarchicalLaw

/-! Integrating the exact rank split gives uniform standardized site
moments for the unweighted hierarchical quadratic proposal. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 14000000 in
theorem exists_lintegral_crossoverHierarchicalFrameSitePowerSum_le
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (k p : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (n : ℕ) {q W : ℝ}
      (hq : 0 ≤ q) (hBulk : q ≤ 1 - δ) (hW : 0 < W) (i : Fin (n + 1)),
        let K := ginibreCyclicComplexRowCovariance n q W
        let hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
        ∫⁻ x, ENNReal.ofReal (crossoverFrameSitePowerSum (Real.sqrt W) p
          (ginibreFrameCloseCoordinates x i)) ∂ginibreFrameHierarchicalLaw n q W hK k ≤ C := by
  obtain ⟨B, _, hDiag⟩ := exists_integral_abs_pow_ginibreScalarTangentFullIncrements_le hδ hδ' p
  let U := ENNReal.ofReal ((Real.sqrt B) ^ p * crossoverStdGaussianAbsMoment p)
  let V := ENNReal.ofReal
    ((Real.sqrt (3 / (2 * min (2 / 3 : ℝ) (2 * δ)))) ^ p * crossoverStdGaussianAbsMoment p)
  induction k with
  | zero =>
    refine ⟨0, by simp, fun n q W hq hBulk hW i ↦ ?_⟩
    have : IsEmpty (FlagLowerEntry 0) := ⟨fun j ↦ Fin.elim0 j.1⟩
    simp [crossoverFrameSitePowerSum]
  | succ k ih =>
    obtain ⟨C, hC, hOld⟩ := ih
    let H : ℝ≥0∞ := ((k * 2 : ℕ) : ℝ≥0∞) * V
    have hH : H ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
    refine ⟨C + (U + H), ENNReal.add_ne_top.mpr
      ⟨hC, ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hH⟩⟩, ?_⟩
    intro n q W hq hBulk hW i K hK
    let μ := ginibreFrameHierarchicalLaw n q W hK
    let ν := ginibreScalarTangentFreeLaw n q W
    let κ := ginibreFrameConditionedRowKernel (k := k) K hK
    let s := Real.sqrt W
    let f (y : Fin n → HermitianMatrixCoordinates (k + 1)) := ENNReal.ofReal
      (crossoverFrameSitePowerSum s p (ginibreFrameCloseCoordinates y i))
    let g (x : Fin n → HermitianMatrixCoordinates k) := ENNReal.ofReal
      (crossoverFrameSitePowerSum s p (ginibreFrameCloseCoordinates x i))
    let d (a : Fin n → ℝ) := ENNReal.ofReal (|s * crossoverScalarFullIncrements a i| ^ p)
    let r (x : Fin n → HermitianMatrixCoordinates k) (a : Fin n → ℝ)
        (b : Fin k × Fin 2) (w : Fin n → Fin k → ℂ) :=
      ENNReal.ofReal (|s * ginibreFrameFullConditionedRowSiteReadout a x w (i, b)| ^ p)
    have hf : Measurable f := ((measurable_crossoverFrameSitePowerSum s p).comp
      ((measurable_pi_apply i).comp measurable_ginibreFrameCloseCoordinates)).ennreal_ofReal
    have hr (x : Fin n → HermitianMatrixCoordinates k) (a : Fin n → ℝ) (b : Fin k × Fin 2) :
        Measurable (r x a b) := by
      have hR : Measurable (ginibreFrameFullConditionedRowSiteReadout a x) :=
        (euclideanCoordinateReadout _).continuous.measurable.comp (measurable_ginibreFrameFullConditionedRowReadout a x)
      have hB : Measurable (fun z : EuclideanSpace ℝ (Fin (n + 1) × (Fin k × Fin 2)) ↦
          ENNReal.ofReal (|s * z (i, b)| ^ p)) := by fun_prop
      exact hB.comp hR
    have hD : (∫⁻ a, d a ∂ν) ≤ U := by
      obtain ⟨hI, hM⟩ := hDiag n hq hBulk hW i
      unfold d
      rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ by positivity)]
      exact ENNReal.ofReal_le_ofReal hM
    have hR (x : Fin n → HermitianMatrixCoordinates k) (a : Fin n → ℝ) (b : Fin k × Fin 2) :
        (∫⁻ w, r x a b w ∂κ (a, x)) ≤ V := by
      obtain ⟨hI, hM⟩ := integral_abs_pow_ginibreFrameFullConditionedRowSiteReadout_le
        hq hδ hBulk hW a x (i, b) p
      unfold r
      rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ by positivity)]
      exact ENNReal.ofReal_le_ofReal hM
    have hInner (x : Fin n → HermitianMatrixCoordinates k) (a : Fin n → ℝ) :
        (∫⁻ w, f (ginibreFrameRankAssemble x a w) ∂κ (a, x)) ≤ d a + H + g x := by
      have he (w : Fin n → Fin k → ℂ) :
          f (ginibreFrameRankAssemble x a w) = d a + (∑ b, r x a b w) + g x := by
        unfold f d r g
        rw [crossoverFrameSitePowerSum_close_assemble,
          ENNReal.ofReal_add (by positivity) (crossoverFrameSitePowerSum_nonneg _ _ _),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
      simp_rw [he]
      rw [lintegral_add_right _ measurable_const, lintegral_add_left measurable_const,
        lintegral_finsetSum _ (fun b _ ↦ hr x a b)]
      simp only [lintegral_const, measure_univ, mul_one]
      have hSum : (∑ b, ∫⁻ w, r x a b w ∂κ (a, x)) ≤ H := by
        calc
          _ ≤ ∑ _ : Fin k × Fin 2, V := Finset.sum_le_sum fun b _ ↦ hR x a b
          _ = _ := by simp [H, Finset.sum_const, nsmul_eq_mul, Fintype.card_prod]
      gcongr
    change (∫⁻ y, f y ∂μ (k + 1)) ≤ _
    rw [lintegral_ginibreFrameHierarchicalLaw_succ q W hK hf]
    change (∫⁻ x, ∫⁻ a, ∫⁻ w, f (ginibreFrameRankAssemble x a w) ∂κ (a, x) ∂ν ∂μ k) ≤ _
    calc
      _ ≤ ∫⁻ x, ∫⁻ a, d a + H + g x ∂ν ∂μ k :=
        lintegral_mono fun x ↦ lintegral_mono fun a ↦ hInner x a
      _ ≤ ∫⁻ x, (U + H) + g x ∂μ k := by
        apply lintegral_mono
        intro x
        change (∫⁻ a, d a + H + g x ∂ν) ≤ (U + H) + g x
        rw [lintegral_add_right _ measurable_const, lintegral_add_right _ measurable_const]
        simp only [lintegral_const, measure_univ, mul_one]
        gcongr
      _ ≤ _ := by
        rw [lintegral_add_left measurable_const]
        simp only [lintegral_const, measure_univ, mul_one]
        rw [add_comm]
        exact add_le_add (hOld n hq hBulk hW i) le_rfl

end NHBandPoisson
