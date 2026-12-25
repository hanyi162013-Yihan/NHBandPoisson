module

public import NHBandPoisson.CrossoverSourceCompactLogAngularSubarc
public import NHBandPoisson.CrossoverSourceCompactFreeMean
public import NHBandPoisson.CrossoverSourceCompactAbsoluteTightness
public import NHBandPoisson.GinibreBandedInverse

/-! The compact heat bridge removes the linear inverse-angular
quadratic source term on the full ring, including the conjugations by
compact-tight invertible paths that can depend on the increments. -/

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

open scoped Matrix.Norms.Elementwise in
private theorem entryNorm_le_crossoverSourceOperatorNorm {k : ℕ} (A : M[k]) :
    ‖fun i b : Fin k ↦ A i b‖ ≤ ginibreMatrixOperatorNorm A := norm_le_ginibreMatrixOperatorNorm A

open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 5500000 in
theorem exists_tendsto_measureReal_norm_crossoverSourceCompactPathTraceZero_gt
    (k : ℕ) (hk : 0 < k) {δ R T : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hT : 0 < T)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (t : ℕ → ℝ) (ht : ∀ j, 0 < t j) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun j ↦ (l j + 1 : ℝ) * t j) atTop (𝓝 T))
    (u : ∀ j, (Fin (l j + 1) → G[k]) → C(unitInterval, M[k]))
    (p : ∀ j, Fin (l j + 1) → unitInterval)
    (hu : ∀ j x i, IsUnit (u j x (p j i)))
    (hPath : ∀ q > 0, ∃ K : Set C(unitInterval, M[k]), IsCompact K ∧
      (∀ v ∈ K, ∀ y, IsUnit (v y)) ∧ ∀ᶠ j in atTop,
        (ginibreSpectralHeatBridge k (t j) (l j)).real {x | u j x ∉ K} ≤ q)
    (D : M[k]) (hD : D.trace = 0) :
    ∃ e : ℝ, ∃ ζ : G[k] → M[k], 0 < e ∧ e ≤ δ ∧ Measurable ζ ∧
      (∀ u, ginibreAngularStepEnergy u < e → ζ u = ginibreHermitianLogNear u.val) ∧
      let Z (j : ℕ) (u : G[k]) := (Real.sqrt (t j))⁻¹ • ζ u
      let ν j := ginibreSpectralHeatBridge k (t j) (l j)
      let F j (x : Fin 2 → G[k]) := crossoverSourceAngularInverseQuadratic (Z j (x 0)) (Z j (x 1))
      let Y j (x : Fin (l j + 1) → G[k]) := ∑ i : Fin (l j + 1),
        u j x (p j i) * (if h : 2 ≤ l j + 1 then
          t j • F j (x ∘ ginibreCyclicWindowIndex h i) else 0) * (u j x (p j i))⁻¹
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
  let X j (x : Fin (l j + 1) → G[k]) (i : Fin (l j + 1)) := if h : 2 ≤ l j + 1 then
    t j • (F j (x ∘ ginibreCyclicWindowIndex h i) - M j) else 0
  let V j (x : Fin (l j + 1) → G[k]) := ∑ i : Fin (l j + 1),
    u j x (p j i) * X j x i * (u j x (p j i))⁻¹
  let z (j : ℕ) (w : G[k]) := ‖fun a b : Fin k ↦ Z j w a b‖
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
  have hFourthStd : ∀ᶠ j in atTop, Integrable (fun u ↦ z j u^4) (η j) ∧
      (∫ u, z j u^4 ∂η j) ≤ C^4 := by
    filter_upwards [ht₀.eventually_le_const zero_lt_one] with j hj
    obtain ⟨_, hLp, hNorm⟩ := hFourth (t j) (ht j) hj
    obtain ⟨hI, hBd⟩ := integral_ginibreMatrixOperatorNorm_log_fourth_le ζ
      (mul_nonneg hC.le (Real.sqrt_nonneg _)) hLp hNorm
    let A (u : G[k]) := (Real.sqrt (t j))⁻¹ ^ 4 * (ginibreMatrixOperatorNorm (ζ u))^4
    have hAI : Integrable A (η j) := hI.const_mul _
    have hLe (u : G[k]) : z j u^4 ≤ A u := by
      have hVec : (fun a b : Fin k ↦ Z j u a b) =
          (Real.sqrt (t j))⁻¹ • (fun a b : Fin k ↦ ζ u a b) := rfl
      simp only [z, hVec, A, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (entryNorm_le_crossoverSourceOperatorNorm _) _) (by positivity)
    have hAZ : Measurable (fun u : G[k] ↦ z j u) := by
      have hVec : Measurable (fun u : G[k] ↦ (fun a b : Fin k ↦ Z j u a b)) := hZ j
      exact hVec.norm
    have hZInt : Integrable (fun u ↦ z j u^4) (η j) := hAI.mono'
      (hAZ.pow_const 4).aestronglyMeasurable (ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]; exact hLe u)
    refine ⟨hZInt, (integral_mono hZInt hAI hLe).trans ?_⟩
    unfold A
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hBd (by positivity)).trans_eq ?_
    field_simp [(Real.sqrt_pos.mpr (ht j)).ne']
  have hScale : Tendsto (fun j ↦ (l j + 1 : ℝ) * (t j)^2) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_assoc, ← pow_two] using hTime.mul ht₀
  have hLp : ∀ᶠ j in atTop, ∀ a b s, MemLp (f a b s j) 2 (P j) ∧
      variance (f a b s j) (P j) ≤ 4 * (k : ℝ)^2 * C^4 := by
    filter_upwards [hFourthStd] with j hj
    exact fun a b s ↦ memLp_and_variance_crossoverSourceAngularInverseQuadratic_free (Z j) (hZ j)
      hj.1 hj.2 a b s
  have hCen (j : ℕ) (hj : Integrable (fun u ↦ z j u^4) (η j)) :
      ∃ c : ℂ, M j = c • (1 : M[k]) := by
    have hZEq (u v : G[k]) : Z j (u * v * u⁻¹) = u.val * Z j v * u.valᴴ := by
      simp only [Z, hEq, Matrix.mul_smul, Matrix.smul_mul]
    simpa [M, P, f, crossoverSourceComplexReadout] using
      exists_eq_smul_one_crossoverSourceCompactAngular_freeMean (ht j) (Z j) (hZ j) hZEq hj
  have hAbsScale : ∀ᶠ j in atTop, (l j + 1 : ℝ) * |t j| ≤ 2 * T :=
    (hTime.eventually_le_const (show T < 2 * T by linarith)).mono fun j hj ↦ by
      simpa only [abs_of_pos (ht j)] using hj
  have hAbs := crossoverSourceCompact_blocks_absolute_tight k 1 l t t ht hT hTime hl
    (show 0 ≤ 2 * T by positivity) hAbsScale F hF hLp
  have hConv : ∀ a > 0, Tendsto (fun j ↦ (ν j).real {x | a < ‖V j x‖}) atTop (𝓝 0) :=
    tendsto_measureReal_crossoverSourceCompact_conjugated_blocks_gt k 1 l t t ht hT hTime hl
      hScale F hF u p hLp hAbs hPath
  intro a ha
  let B := (k : ℝ) * ‖D‖ + 1
  have hB : 0 < B := by unfold B; positivity
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ (hConv (a / B) (div_pos ha hB))
  filter_upwards [hFourthStd, hl.eventually_ge_atTop 1] with j hJ hj
  have hFit : 2 ≤ l j + 1 := by omega
  obtain ⟨c, hc⟩ := hCen j hJ.1
  refine measureReal_mono (fun x hx ↦ ?_) (measure_ne_top _ _)
  have hTrace : (D * V j x).trace = (D * Y j x).trace := by
    simp only [V, Y, X, dite_eq_left hFit, Matrix.mul_sum, Matrix.trace_sum]
    apply Finset.sum_congr rfl
    intro i _
    let U := u j x (p j i)
    let S := F j (x ∘ ginibreCyclicWindowIndex hFit i)
    have hU : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det _).mp (hu j x i)
    have hScalar : (D * (U * (t j • M j) * U⁻¹)).trace = 0 := by
      simp only [hc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_nonsing_inv _ hU,
        Matrix.trace_smul, hD, smul_zero]
    change (D * (U * (t j • (S - M j)) * U⁻¹)).trace = (D * (U * (t j • S) * U⁻¹)).trace
    simp only [smul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, hScalar, sub_zero]
  have hNorm : ‖(D * V j x).trace‖ ≤ B * ‖V j x‖ := by
    have hTr (A : M[k]) : ‖A.trace‖ ≤ (k : ℝ) * ‖A‖ := by
      refine (norm_sum_le _ _).trans ?_
      exact (Finset.sum_le_sum (fun i _ ↦ norm_entry_le_ginibreL2OperatorNorm A i i)).trans_eq
        (by simp [nsmul_eq_mul])
    refine (hTr _).trans ?_
    have hP := mul_le_mul_of_nonneg_left (norm_mul_le D (V j x)) (Nat.cast_nonneg k)
    exact hP.trans ((by ring : (k : ℝ) * (‖D‖ * ‖V j x‖) =
      ((k : ℝ) * ‖D‖) * ‖V j x‖).le.trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)))
  have hSmall : a < B * ‖V j x‖ := (show a < ‖(D * Y j x).trace‖ from hx).trans_le (hTrace ▸ hNorm)
  exact (div_lt_iff₀ hB).mpr (by simpa only [mul_comm B] using hSmall)

end NHBandPoisson
