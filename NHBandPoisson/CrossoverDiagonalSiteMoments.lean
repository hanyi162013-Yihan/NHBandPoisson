module

public import NHBandPoisson.CrossoverConditionedShearSiteMoments
public import NHBandPoisson.QuadraticRingWeightedPrefix
public import NHBandPoisson.GinibreFrameDiagonalRowIntegral

/-! The independent additive diagonal bridge has bounded standardized
moments at every site, including its closing coordinate. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Topology NNReal

namespace NHBandPoisson

def crossoverScalarFullIncrements {n : ℕ} (a : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc a (-(∑ i, a i))

theorem continuous_crossoverScalarFullIncrements {n : ℕ} :
    Continuous (crossoverScalarFullIncrements (n := n)) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [crossoverScalarFullIncrements, Fin.snoc_last]
    fun_prop
  · simp only [crossoverScalarFullIncrements, Fin.snoc_castSucc]
    exact continuous_apply j

theorem crossoverScalarFullIncrements_ringFreeIncrements {n : ℕ}
    (a : RingIncrements (n + 1)) :
    crossoverScalarFullIncrements (ringFreeIncrements a) = a.val := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [crossoverScalarFullIncrements, Fin.snoc_last, ringFreeIncrements]
    have h : (∑ i : Fin (n + 1), a.val i) = 0 := a.property
    rw [Fin.sum_univ_castSucc] at h
    linarith
  · simp only [crossoverScalarFullIncrements, Fin.snoc_castSucc, ringFreeIncrements]

theorem exists_integral_abs_pow_ginibreScalarTangentFullIncrements_le {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (p : ℕ) :
    ∃ B > 0, ∀ (n : ℕ) {q W : ℝ}, 0 ≤ q → q ≤ 1 - δ → 0 < W →
      ∀ i : Fin (n + 1),
        let μ := ginibreScalarTangentFreeLaw n q W
        let f (a : Fin n → ℝ) := |Real.sqrt W * crossoverScalarFullIncrements a i| ^ p
        Integrable f μ ∧ (∫ a, f a ∂μ) ≤ (Real.sqrt B) ^ p * crossoverStdGaussianAbsMoment p := by
  obtain ⟨B, hB, hCov⟩ := exists_quadraticRingGaussianIncrementLaw_covariance_bound hδ hδ'
  refine ⟨B, hB, ?_⟩
  intro n q W hq hBulk hW i μ f
  obtain ⟨C, hC, hUpper, hLaw⟩ := hCov n hq hBulk hW
  have hDiag : C i i ≤ B / W := by
    have h := hUpper.diag_nonneg (i := i)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one,
      Real.coe_toNNReal _ (by positivity : 0 ≤ B / W)] at h
    exact sub_nonneg.mp h
  let T (a : Fin n → ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 (crossoverScalarFullIncrements a)
  have hT : Measurable T := (MeasurableEquiv.toLp 2 _).measurable.comp
    continuous_crossoverScalarFullIncrements.measurable
  have hMap : μ.map T = multivariateGaussian 0 C := by
    unfold μ ginibreScalarTangentFreeLaw
    rw [Measure.map_map hT continuous_ringFreeIncrements.measurable]
    have hComp (b : RingIncrements (n + 1)) : T (ringFreeIncrements b) = WithLp.toLp 2 b.val := by
      unfold T
      rw [crossoverScalarFullIncrements_ringFreeIncrements]
    simpa only [Function.comp_def, hComp] using hLaw
  let F (z : EuclideanSpace ℝ (Fin (n + 1))) := |Real.sqrt W * z i| ^ p
  have hF : Measurable F := by unfold F; fun_prop
  obtain ⟨hI, hMean⟩ := integral_abs_pow_multivariateGaussian_coordinate_standardized_le hC i hW hDiag p
  change Integrable (F ∘ T) μ ∧ (∫ a, F (T a) ∂μ) ≤ _
  rw [← integrable_map_measure hF.aestronglyMeasurable hT.aemeasurable,
    ← integral_map hT.aemeasurable hF.aestronglyMeasurable, hMap]
  exact ⟨hI, hMean⟩

end NHBandPoisson
