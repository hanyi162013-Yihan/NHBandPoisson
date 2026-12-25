module

public import NHBandPoisson.OpenPathBoundaryRegressionBound
public import NHBandPoisson.SphericalMaximumGumbel
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.TightNormed

/-! The boundary increments of the tilted Gaussian become independent of
the rescaled path when the path length tends to infinity. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

open PlanarPoissonSample

private theorem tendsto_measureReal_norm_gt_of_weak_limit {I : Type*} [Fintype I]
    {P : ℕ → ProbabilityMeasure (EuclideanSpace ℝ I)} {Q : ProbabilityMeasure _}
    (hP : Tendsto P atTop (𝓝 Q)) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    Tendsto (fun n ↦ (P n : Measure (EuclideanSpace ℝ (I))).real {y | r n < ‖y‖}) atTop (𝓝 0) := by
  have hCompact := hP.isCompact_insert_range
  have hClosure : IsCompact (closure (range P)) :=
    hCompact.of_isClosed_subset isClosed_closure
      (closure_minimal (subset_insert _ _) hCompact.isClosed)
  have hTight := isTightMeasureSet_of_isCompact_closure hClosure
  have hTail := (tendsto_measure_norm_gt_of_isTightMeasureSet hTight).comp hr
  have hSmall : Tendsto (fun n ↦ (P n : Measure (EuclideanSpace ℝ (I))) {y | r n < ‖y‖}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTail
      (fun _ ↦ zero_le) fun n ↦ le_iSup_of_le (P n : Measure _)
        (le_iSup_of_le ⟨P n, mem_range_self n, rfl⟩ le_rfl)
  simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hSmall

def openPathAndBoundaryPair (n : ℕ) (x : Fin (n + 1) → ℝ) :
    C(unitInterval, ℝ) × EuclideanSpace ℝ (Fin 2) :=
  (quadraticOpenInterpolatedPath n (Real.sqrt (1 / ((n + 1 : ℕ) : ℝ))) (WithLp.toLp 2 x),
    openPathBoundaryPair x)

theorem continuous_openPathAndBoundaryPair (n : ℕ) :
    Continuous (openPathAndBoundaryPair n) :=
  ((quadraticOpenInterpolatedPath n _).continuous.comp
    (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) ↦ ℝ))).prodMk (continuous_openPathBoundaryPair n)

def openPathAndCoordinates {I : Type*} [Fintype I] (n : ℕ) (e : I → Fin (n + 1))
    (x : Fin (n + 1) → ℝ) : C(unitInterval, ℝ) × EuclideanSpace ℝ I :=
  (quadraticOpenInterpolatedPath n (Real.sqrt (1 / ((n + 1 : ℕ) : ℝ))) (WithLp.toLp 2 x),
    gaussianCoordinateMap e (WithLp.toLp 2 x))

theorem continuous_openPathAndCoordinates {I : Type*} [Fintype I] (n : ℕ) (e : I → Fin (n + 1)) :
    Continuous (openPathAndCoordinates n e) :=
  (((quadraticOpenInterpolatedPath n _).continuous.prodMk (gaussianCoordinateMap e).continuous).comp
    (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) ↦ ℝ)))

private theorem openPathFlatLinearTiltedIncrementLaw_eq_gaussian_map_ofLp
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) {n : ℕ} (v : Fin (n + 1) → ℝ) :
    (openPathFlatLinearTiltedIncrementLaw hq hq' v : Measure _) =
      (multivariateGaussian (openPathFlatLinearTiltShift q v) (openPathFlatPrecision q n)⁻¹).map
        WithLp.ofLp := by
  rw [openPathFlatLinearTiltedIncrementLaw_eq_map_add, openPathFlatQuadraticIncrementLaw,
    inv_one, one_smul, ← multivariateGaussian_zero_map_add_right _ (openPathFlatLinearTiltShift q v),
    Measure.map_map]
  · rfl
  · exact (PiLp.continuous_ofLp 2 (fun _ : Fin (n + 1) ↦ ℝ)).measurable
  · fun_prop

set_option maxHeartbeats 800000 in
theorem tendsto_openPathFlatLinearTiltedIncrementLaw_pathAndCoordinates {I : Type*} [Fintype I] [DecidableEq I]
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (v : (n : ℕ) → Fin (m n + 1) → ℝ) {R : ℝ} (hv : ∀ᶠ n in atTop, (∑ i, |v n i|) ≤ R)
    (e : (n : ℕ) → I → Fin (m n + 1)) (Q : ProbabilityMeasure (EuclideanSpace ℝ I))
    (hCoordinates : Tendsto (fun n ↦ (openPathFlatLinearTiltedIncrementLaw (q := 2 / 5)
      (by norm_num) (by norm_num) (v n)).map (fun x ↦ gaussianCoordinateMap (e n) (WithLp.toLp 2 x))) atTop (𝓝 Q))
    (hRegression : ∃ C > (0 : ℝ), ∀ᶠ n in atTop,
      let A := (openPathFlatPrecision (2 / 5) (m n))⁻¹
      IsUnit (A.submatrix (e n) (e n)).det ∧ ∀ y : I → ℝ,
        (∑ i, |(gaussianCoordinateRegression A (e n) *ᵥ y) i|) ≤ C * ∑ j, |y j|) :
    Tendsto (fun n ↦ (openPathFlatLinearTiltedIncrementLaw (q := 2 / 5) (by norm_num) (by norm_num) (v n)).map
      (openPathAndCoordinates (m n) (e n))) atTop
      (𝓝 ((poissonSwitchBrownianPathLaw.map (fun f ↦ quadraticRingBridgeScale (2 / 5) • f)).prod Q)) := by
  let q : ℝ := 2 / 5
  have hq : 0 ≤ q := by norm_num [q]
  have hq' : q < 1 := by norm_num [q]
  let A (n : ℕ) := (openPathFlatPrecision q (m n))⁻¹
  let u (n : ℕ) := openPathFlatLinearTiltShift q (v n)
  let Ω (n : ℕ) := EuclideanSpace ℝ (Fin (m n + 1))
  let μ (n : ℕ) : Measure (Ω n) := multivariateGaussian (u n) (A n)
  let _ : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦ by unfold μ; infer_instance
  let M (n : ℕ) : ℝ := (m n + 1 : ℕ)
  let F (n : ℕ) := quadraticOpenInterpolatedPath (m n) (Real.sqrt (1 / M n))
  let G (n : ℕ) (x : Ω n) := F n (WithLp.toLp 2 (gaussianCoordinateResidual (A n) (e n) x.ofLp))
  let Y (n : ℕ) := gaussianCoordinateMap (e n)
  have hF (n : ℕ) : Measurable (F n) := (F n).continuous.measurable
  have hG (n : ℕ) : Measurable (G n) := ((F n).continuous.comp
    ((PiLp.continuous_toLp 2 (fun _ : Fin (m n + 1) ↦ ℝ)).comp
      ((continuous_gaussianCoordinateResidual (A n) (e n)).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin (m n + 1) ↦ ℝ))))).measurable
  have hY (n : ℕ) : Measurable (Y n) := (Y n).continuous.measurable
  let P := poissonSwitchBrownianPathLaw.map (fun f ↦ quadraticRingBridgeScale q • f)
  have hLaw (n : ℕ) :
      (openPathFlatLinearTiltedIncrementLaw hq hq' (v n) : Measure _) =
        (μ n).map WithLp.ofLp := openPathFlatLinearTiltedIncrementLaw_eq_gaussian_map_ofLp hq hq' (v n)
  have hOfLp (n : ℕ) : Measurable (WithLp.ofLp : Ω n → Fin (m n + 1) → ℝ) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin (m n + 1) ↦ ℝ)).measurable
  have hYLimit : Tendsto (fun n ↦ observationLaw (μ n) (hY n)) atTop (𝓝 Q) := by
    refine hCoordinates.congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, hLaw]
    change Measure.map ((Y n) ∘ WithLp.toLp 2) (Measure.map WithLp.ofLp (μ n)) = _
    rw [Measure.map_map ((Y n).continuous.comp
      (PiLp.continuous_toLp 2 (fun _ : Fin (m n + 1) ↦ ℝ))).measurable (hOfLp n)]
    rfl
  have hFLimit : Tendsto (fun n ↦ observationLaw (μ n) (hF n)) atTop (𝓝 P) := by
    refine (tendsto_openPathFlatLinearTiltedPathLaw_scaledBrownian
      (by norm_num [q] : 1 / 4 ≤ q) (by norm_num [q] : q ≤ 1 / 2) m hm v hv).congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    rw [openPathFlatLinearTiltedPathLaw_eq_readout hq hq']
    change ((openPathFlatQuadraticIncrementLaw q 1 (m n)).tilted (fun x ↦ v n ⬝ᵥ x.ofLp)).map (F n)
      = (μ n).map (F n)
    rw [openPathFlatQuadraticIncrementLaw, inv_one, one_smul,
      multivariateGaussian_zero_tilted_linear (posDef_openPathFlatPrecision hq hq' (m n)).inv (v n),
      multivariateGaussian_zero_map_add_right]
    rfl
  obtain ⟨K, hK, hReg⟩ := hRegression
  let D : ℝ := (Fintype.card I : ℝ) + 1
  have hD : 0 < D := by unfold D; positivity
  have hM : Tendsto M atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_succ (m n)) hm)
  have hClose (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ (μ n).real {x | ε < dist (F n x) (G n x)}) atTop (𝓝 0) := by
    let r (n : ℕ) := (ε / (D * K)) * Real.sqrt (M n)
    have hr : Tendsto r atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp hM).const_mul_atTop (div_pos hε (by positivity))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (tendsto_measureReal_norm_gt_of_weak_limit hYLimit hr)
    filter_upwards [hReg] with n hn
    change (μ n).real _ ≤ ((μ n).map (Y n)).real _
    rw [map_measureReal_apply (hY n) (measurableSet_lt measurable_const measurable_norm)]
    apply measureReal_mono (h₂ := measure_ne_top (μ n) _)
    intro x hx
    change ε < dist (F n x) (G n x) at hx
    change r n < ‖Y n x‖
    let B := gaussianCoordinateRegression (A n) (e n)
    let y := (Y n x).ofLp
    let s := Real.sqrt (M n)
    have hs : 0 < s := Real.sqrt_pos.mpr (by unfold M; positivity)
    have hDiff : x - WithLp.toLp 2 (gaussianCoordinateResidual (A n) (e n) x.ofLp) =
        WithLp.toLp 2 (B *ᵥ y) := by
      apply WithLp.ofLp_injective
      change x.ofLp - (x.ofLp - B *ᵥ y) = B *ᵥ y
      abel
    have hSum : (∑ j : I, |y j|) ≤ D * ‖Y n x‖ := by
      calc
        _ ≤ ∑ _j : I, ‖Y n x‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [← Real.norm_eq_abs]
          exact PiLp.norm_apply_le (Y n x) j
        _ ≤ _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by unfold D; linarith) (norm_nonneg _)
    have hDist : dist (F n x) (G n x) ≤ (D * K * ‖Y n x‖) / s := by
      rw [dist_eq_norm, ← map_sub, hDiff]
      calc
        _ ≤ Real.sqrt (1 / M n) * ∑ i, |(B *ᵥ y) i| :=
          norm_quadraticOpenInterpolatedPath_le_sum_abs (Real.sqrt_nonneg _) _
        _ ≤ Real.sqrt (1 / M n) * (K * (D * ‖Y n x‖)) :=
          mul_le_mul_of_nonneg_left ((hn.2 y).trans (mul_le_mul_of_nonneg_left hSum hK.le))
            (Real.sqrt_nonneg _)
        _ = _ := by rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]; unfold s; ring
    change ε / (D * K) * s < ‖Y n x‖
    rw [div_mul_eq_mul_div, div_lt_iff₀ (mul_pos hD hK), mul_comm ‖Y n x‖]
    exact (lt_div_iff₀ hs).mp (hx.trans_le hDist)
  have hGLimit := tendsto_observationLaw_of_dist_tendsto_zero μ hF hG hFLimit hClose
  let J (n : ℕ) (x : Ω n) := (G n x, Y n x)
  let H (n : ℕ) (x : Ω n) := (F n x, Y n x)
  have hJ (n : ℕ) : Measurable (J n) := (hG n).prodMk (hY n)
  have hH (n : ℕ) : Measurable (H n) := (hF n).prodMk (hY n)
  have hProd : ∀ᶠ n in atTop, observationLaw (μ n) (hJ n) =
      (observationLaw (μ n) (hG n)).prod (observationLaw (μ n) (hY n)) := by
    filter_upwards [hReg] with n hn
    have hA := (posDef_openPathFlatPrecision hq hq' (m n)).inv.posSemidef
    have hI := indepFun_gaussianCoordinateResidual (u n) hA (e n) hn.1
    have hI' : IndepFun (G n) (Y n) (μ n) := hI.comp
      ((F n).continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin (m n + 1) ↦ ℝ))).measurable
      (PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).measurable
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_prod]
    exact hI'.map_prod_eq_prod_map_map (hG n).aemeasurable (hY n).aemeasurable
  have hJLimit : Tendsto (fun n ↦ observationLaw (μ n) (hJ n)) atTop (𝓝 (P.prod Q)) :=
    (ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      (hGLimit.prodMk_nhds hYLimit)).congr' (hProd.mono fun _ h ↦ h.symm)
  have hHLimit := tendsto_observationLaw_of_dist_tendsto_zero μ hJ hH hJLimit fun ε hε ↦ by
    simpa only [J, H, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm] using hClose ε hε
  refine hHLimit.congr fun n ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, hLaw, Measure.map_map
    (continuous_openPathAndCoordinates (m n) (e n)).measurable (hOfLp n)]
  rfl

set_option maxHeartbeats 800000 in
theorem tendsto_openPathFlatLinearTiltedIncrementLaw_pathAndBoundaryPair
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) {a : ℕ → ℝ} {a₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀))
    {R : ℝ} (hv : ∀ᶠ n in atTop, (∑ i, |(a n • openPathBoundaryDifference (m n)) i|) ≤ R) :
    Tendsto (fun n ↦ (openPathFlatLinearTiltedIncrementLaw (q := 2 / 5) (by norm_num) (by norm_num)
        (a n • openPathBoundaryDifference (m n))).map (openPathAndBoundaryPair (m n))) atTop
      (𝓝 ((poissonSwitchBrownianPathLaw.map (fun f ↦ quadraticRingBridgeScale (2 / 5) • f)).prod
        (multivariateGaussianProbabilityLaw (openPathTwoFifthsBoundaryPairMean a₀)
          openPathTwoFifthsBoundaryPairCovariance))) :=
  tendsto_openPathFlatLinearTiltedIncrementLaw_pathAndCoordinates m hm
    (fun n ↦ a n • openPathBoundaryDifference (m n)) hv (fun n ↦ openPathBoundaryIndex (m n))
    (multivariateGaussianProbabilityLaw (openPathTwoFifthsBoundaryPairMean a₀) openPathTwoFifthsBoundaryPairCovariance)
    (tendsto_openPathFlatLinearTiltedIncrementLaw_boundaryPair m hm ha)
    (exists_openPathTwoFifths_boundaryRegression_sum_abs_le m hm)

end NHBandPoisson
