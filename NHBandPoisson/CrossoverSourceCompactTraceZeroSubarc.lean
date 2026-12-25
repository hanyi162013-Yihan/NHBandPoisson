module

public import NHBandPoisson.CrossoverSourceCompactLogAngularSubarc
public import NHBandPoisson.CrossoverSourceCompactFreeMean
public import NHBandPoisson.GinibreLocalAngularAlgebra

/-! The compact heat bridge averages remove the linear inverse-angular
quadratic term against every fixed traceless source on proper subarcs. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

open scoped Matrix.Norms.Operator in
private theorem integral_ginibreMatrixOperatorNorm_log_fourth_le {k : ℕ}
    {μ : Measure G[k]} [IsFiniteMeasure μ] (ζ : G[k] → M[k]) {C : ℝ} (hC : 0 ≤ C)
    (hLp : MemLp ζ 4 μ) (hNorm : eLpNorm ζ 4 μ ≤ ENNReal.ofReal C) :
    Integrable (fun u ↦ ginibreMatrixOperatorNorm (ζ u)^4) μ ∧
      (∫ u, ginibreMatrixOperatorNorm (ζ u)^4 ∂μ) ≤ C^4 := by
  exact ⟨(show MemLp ζ ((4 : ℕ) : ℝ≥0∞) μ from hLp).integrable_norm_pow',
    integral_norm_pow_le_of_eLpNorm_le_ofReal μ (by decide : 0 < (4 : ℕ)) hC hLp hNorm⟩

open scoped Matrix.Norms.Elementwise

set_option maxHeartbeats 1600000 in
theorem exists_tendsto_measureReal_norm_crossoverSourceCompactTraceZeroSubarc_gt
    (k : ℕ) (hk : 0 < k) {δ R T : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hT : 0 < T)
    (l m : ℕ → ℕ) (hFit : ∀ j, 1 + m j ≤ l j)
    (hReserve : ∀ᶠ j in atTop, l j + 1 ≤ 3 * (l j + 1 - (1 + m j)))
    (t : ℕ → ℝ) (ht : ∀ j, 0 < t j) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun j ↦ (l j + 1 : ℝ) * t j) atTop (𝓝 T))
    (start : ∀ j, Fin (l j + 1)) (D : M[k]) (hD : D.trace = 0) :
    ∃ e : ℝ, ∃ ζ : G[k] → M[k], 0 < e ∧ e ≤ δ ∧ Measurable ζ ∧
      (∀ u, ginibreAngularStepEnergy u < e → ζ u = ginibreHermitianLogNear u.val) ∧
      let Z (j : ℕ) (u : G[k]) := (Real.sqrt (t j))⁻¹ • ζ u
      let ν j := ginibreSpectralHeatBridge k (t j) (l j)
      let F j (x : Fin 2 → G[k]) := crossoverSourceAngularInverseQuadratic (Z j (x 0)) (Z j (x 1))
      let Y j (x : Fin (l j + 1) → G[k]) := t j • ∑ i : Fin (m j),
        F j (x ∘ ginibreCyclicWindowIndex (by have := hFit j; omega : 2 ≤ l j + 1)
          (ginibreCyclicWindowIndex (by have := hFit j; omega : m j ≤ l j + 1) (start j) i))
      ∀ a > 0, Tendsto (fun j ↦ (ν j).real {x | a < ‖(D * Y j x).trace‖}) atTop (𝓝 0) := by
  obtain ⟨s, hs, hConj⟩ := exists_crossoverSourceCompactLog_conj_radius k
  obtain ⟨e, ζ, he, heδ, hζ, _, _, hLog, hZero, hCut, hMom⟩ :=
    exists_ginibreSpectralHeatLog_moments k hk δ (min R s) hδ (lt_min hR hs)
  have hEq := hConj e ζ hLog hZero (fun u ↦ (hCut u).trans (min_le_right _ _))
  refine ⟨e, ζ, he, heδ, hζ, fun u hu ↦ (hLog u hu).1, ?_⟩
  intro Z ν F Y
  let η j := H[k].withDensity (ginibreSpectralHeatKernel k (t j))
  let : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦
    isProbabilityMeasure_ginibreSpectralHeatBridge k (ht j) _

  let P j := Measure.pi (fun _ : Fin 2 ↦ η j)
  let f (a b : Fin k) (r : Fin 2) (j : ℕ) (x : Fin 2 → G[k]) :=
    crossoverSourceComplexReadout r (F j x a b)
  let M (j : ℕ) := Matrix.of (fun a b ↦ (⟨∫ x, f a b 0 j x ∂P j, ∫ x, f a b 1 j x ∂P j⟩ : ℂ))
  let X j (x : Fin (l j + 1) → G[k]) := t j • ∑ i : Fin (m j),
    (F j (x ∘ ginibreCyclicWindowIndex (by have := hFit j; omega : 2 ≤ l j + 1)
      (ginibreCyclicWindowIndex (by have := hFit j; omega : m j ≤ l j + 1) (start j) i)) - M j)
  let : ∀ j, IsProbabilityMeasure (η j) := fun j ↦
    isProbabilityMeasure_ginibreSpectralHeatStep k (t j) (ht j)
  obtain ⟨C, hC, hFourth⟩ := hMom 4 (by decide)
  have hZ (j : ℕ) : Measurable (Z j) := by
    refine Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ ?_
    simp only [Z, Matrix.smul_apply]
    have hEntry : Measurable (fun u : G[k] ↦ ζ u a b) :=
      (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hζ)
    exact hEntry.const_smul ((Real.sqrt (t j))⁻¹)
  have hF (j : ℕ) : Measurable (F j) := measurable_crossoverSourceAngularInverseQuadratic
    ((hZ j).comp (measurable_pi_apply 0)) ((hZ j).comp (measurable_pi_apply 1))
  have hFourthStd : ∀ᶠ j in atTop, Integrable (fun u ↦ ‖Z j u‖^4) (η j) ∧
      (∫ u, ‖Z j u‖^4 ∂η j) ≤ C^4 := by
    filter_upwards [ht₀.eventually_le_const zero_lt_one] with j hj
    obtain ⟨_, hLp, hNorm⟩ := hFourth (t j) (ht j) hj
    obtain ⟨hI, hBd⟩ := integral_ginibreMatrixOperatorNorm_log_fourth_le ζ
      (mul_nonneg hC.le (Real.sqrt_nonneg _)) hLp hNorm
    let A (u : G[k]) := (Real.sqrt (t j))⁻¹ ^ 4 * (ginibreMatrixOperatorNorm (ζ u))^4
    have hAI : Integrable A (η j) := hI.const_mul _
    have hLe (u : G[k]) : ‖Z j u‖^4 ≤ A u := by
      simp only [Z, A, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_le_ginibreMatrixOperatorNorm _) _) (by positivity)
    have hAZ : Measurable (fun u : G[k] ↦ ‖Z j u‖) := by
      simp only [Matrix.norm_def]
      have hVec : Measurable (fun u : G[k] ↦ (fun a b : Fin k ↦ Z j u a b)) := hZ j
      exact hVec.norm
    have hZInt : Integrable (fun u ↦ ‖Z j u‖^4) (η j) := hAI.mono'
      (hAZ.pow_const 4).aestronglyMeasurable (ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]; exact hLe u)
    refine ⟨hZInt, (integral_mono hZInt hAI hLe).trans ?_⟩
    unfold A
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hBd (by positivity)).trans_eq ?_
    field_simp [(Real.sqrt_pos.mpr (ht j)).ne']
  have hScale : Tendsto (fun j ↦ ((1 + m j : ℕ) : ℝ) * (t j)^2) atTop (𝓝 0) := by
    have h := hTime.mul ht₀
    rw [mul_zero] at h
    refine squeeze_zero' (.of_forall fun _ ↦ by positivity) (.of_forall fun j ↦ ?_) h
    rw [mul_assoc, ← pow_two]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hFit j).trans (Nat.le_succ _)) (sq_nonneg _)
  have hLp : ∀ᶠ j in atTop, ∀ a b s, MemLp (f a b s j) 2 (P j) ∧
      variance (f a b s j) (P j) ≤ 4 * (k : ℝ)^2 * C^4 := by
    filter_upwards [hFourthStd] with j hj
    exact fun a b s ↦ memLp_and_variance_crossoverSourceAngularInverseQuadratic_free (Z j) (hZ j)
      hj.1 hj.2 a b s
  have hCen (j : ℕ) (hj : Integrable (fun u ↦ ‖Z j u‖^4) (η j)) :
      ∃ c : ℂ, M j = c • (1 : M[k]) := by
    have hZEq (u v : G[k]) : Z j (u * v * u⁻¹) = u.val * Z j v * u.valᴴ := by
      simp only [Z, hEq, Matrix.mul_smul, Matrix.smul_mul]
    simpa [M, P, f, crossoverSourceComplexReadout] using
      exists_eq_smul_one_crossoverSourceCompactAngular_freeMean (ht j) (Z j) (hZ j) hZEq hj
  have hConv : ∀ a > 0, Tendsto (fun j ↦ (ν j).real {x | a < ‖X j x‖}) atTop (𝓝 0) :=
    tendsto_measureReal_norm_crossoverSourceCompactMatrixSubarc_gt k 1 l m hFit hReserve t t ht hT
      hTime hScale start F hF hLp
  intro a ha
  let B := (k : ℝ)^2 * ‖D‖ + 1
  have hB : 0 < B := by unfold B; positivity
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ (hConv (a / B) (div_pos ha hB))
  filter_upwards [hFourthStd] with j hJ
  obtain ⟨c, hc⟩ := hCen j hJ.1
  refine measureReal_mono (fun x hx ↦ ?_) (measure_ne_top _ _)
  have hTrace : (D * X j x).trace = (D * Y j x).trace := by
    have hScalar : (D * M j).trace = 0 := by
      rw [hc, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hD, smul_zero]
    simp only [X, Y, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum,
      Matrix.mul_sub, Matrix.trace_sub, hScalar, sub_zero]
  have hNorm : ‖(D * X j x).trace‖ ≤ B * ‖X j x‖ := by
    refine (norm_trace_le_card_mul_entrywise_norm _).trans ?_
    have hP := mul_le_mul_of_nonneg_left (norm_mul_matrix_entrywise_le D (X j x)) (Nat.cast_nonneg k)
    refine hP.trans ?_
    unfold B
    rw [pow_two]
    ring_nf
    have hN := norm_nonneg (X j x)
    linarith only [hN]
  have hSmall : a < B * ‖X j x‖ := (show a < ‖(D * Y j x).trace‖ from hx).trans_le (hTrace ▸ hNorm)
  exact (div_lt_iff₀ hB).mpr (by simpa only [mul_comm B] using hSmall)

end NHBandPoisson
