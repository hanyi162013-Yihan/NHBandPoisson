module

public import NHBandPoisson.OpenPathFlatGaussianInnovation
public import NHBandPoisson.OpenPathFlatTiltedDrift

/-! A linear tilt whose coefficient vector has bounded absolute sum
creates a negligible shift of the scaled cumulative Gaussian path. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

open PlanarPoissonSample

theorem exists_sum_abs_openPathFlatPrecision_inv_mulVec_le {q : ℝ}
    (hq : 1 / 4 ≤ q) (hq' : q ≤ 1 / 2) :
    ∃ B > (0 : ℝ), ∀ n (v : Fin (n + 1) → ℝ),
      (∑ i, |((openPathFlatPrecision q n)⁻¹ *ᵥ v) i|) ≤ B * ∑ i, |v i| := by
  obtain ⟨K, hK, hInnovation⟩ := exists_openPathFlatPrecision_inverse_innovation hq hq'
  refine ⟨K ^ 2, pow_pos hK _, ?_⟩
  intro n v
  obtain ⟨A, hA, hSum, hTranspose⟩ := hInnovation n
  rw [← hA, ← Matrix.mulVec_mulVec]
  exact (hSum _).trans ((mul_le_mul_of_nonneg_left (hTranspose v) hK.le).trans_eq (by ring))

def openPathFlatLinearTiltShift {n : ℕ} (q : ℝ) (v : Fin (n + 1) → ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 ((openPathFlatPrecision q n)⁻¹ *ᵥ v)

def openPathFlatLinearTiltDrift {n : ℕ} (q : ℝ) (v : Fin (n + 1) → ℝ) : C(unitInterval, ℝ) :=
  quadraticOpenInterpolatedPath n (Real.sqrt (1 / ((n + 1 : ℕ) : ℝ))) (openPathFlatLinearTiltShift q v)

def openPathFlatLinearTiltedPathLaw {n : ℕ} (q : ℝ) (v : Fin (n + 1) → ℝ) :
    ProbabilityMeasure C(unitInterval, ℝ) :=
  ((openPathFlatQuadraticPathLaw q 1 n).prod (diracProba (openPathFlatLinearTiltDrift q v))).map
    addOpenPathDrift

theorem openPathFlatLinearTiltedPathLaw_eq_readout {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    {n : ℕ} (v : Fin (n + 1) → ℝ) :
    (openPathFlatLinearTiltedPathLaw q v : Measure C(unitInterval, ℝ)) =
      ((openPathFlatQuadraticIncrementLaw q 1 n).tilted (fun x ↦ v ⬝ᵥ x.ofLp)).map
        (quadraticOpenInterpolatedPath n (Real.sqrt (1 / ((n + 1 : ℕ) : ℝ)))) := by
  let μ := openPathFlatQuadraticIncrementLaw q 1 n
  let T := quadraticOpenInterpolatedPath n (Real.sqrt (1 / ((n + 1 : ℕ) : ℝ)))
  let d := openPathFlatLinearTiltDrift q v
  let g (x : EuclideanSpace ℝ (Fin (n + 1))) := x + openPathFlatLinearTiltShift q v
  let h (x : C(unitInterval, ℝ)) := (x, d)
  have hg : Continuous g := continuous_id.add continuous_const
  have hh : Continuous h := continuous_id.prodMk continuous_const
  have hAdd : Continuous addOpenPathDrift := continuous_fst.add continuous_snd
  have hTilt : μ.tilted (fun x ↦ v ⬝ᵥ x.ofLp) = μ.map g := by
    unfold μ g openPathFlatQuadraticIncrementLaw openPathFlatLinearTiltShift
    rw [inv_one, one_smul]
    exact multivariateGaussian_zero_tilted_linear (posDef_openPathFlatPrecision hq hq' n).inv v
  rw [hTilt, Measure.map_map T.continuous.measurable hg.measurable]
  unfold openPathFlatLinearTiltedPathLaw
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
  change ((μ.map T).prod (Measure.dirac d)).map addOpenPathDrift = _
  let _ : IsProbabilityMeasure μ := by unfold μ openPathFlatQuadraticIncrementLaw; infer_instance
  let _ : IsProbabilityMeasure (μ.map T) := (Measure.isProbabilityMeasure_map_iff T.continuous.measurable.aemeasurable).mpr inferInstance
  rw [Measure.prod_dirac, Measure.map_map hAdd.measurable hh.measurable,
    Measure.map_map (hAdd.comp hh).measurable T.continuous.measurable]
  congr 1
  funext x
  change T x + d = T (x + openPathFlatLinearTiltShift q v)
  rw [map_add]
  rfl

theorem tendsto_openPathFlatLinearTiltDrift_zero {q : ℝ} (hq : 1 / 4 ≤ q) (hq' : q ≤ 1 / 2)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (v : (n : ℕ) → Fin (k n + 1) → ℝ)
    {R : ℝ} (hv : ∀ᶠ n in atTop, (∑ i, |v n i|) ≤ R) :
    Tendsto (fun n ↦ openPathFlatLinearTiltDrift q (v n)) atTop (𝓝 0) := by
  obtain ⟨B, hB, hInv⟩ := exists_sum_abs_openPathFlatPrecision_inv_mulVec_le hq hq'
  let M (n : ℕ) : ℝ := (k n + 1 : ℕ)
  have hM : Tendsto M atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hk)
  have hInvM : Tendsto (fun n ↦ 1 / M n) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hM
  have h := ((Real.continuous_sqrt.tendsto 0).comp hInvM).mul_const (B * R)
  simp only [Real.sqrt_zero, zero_mul, Function.comp_def] at h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h
  filter_upwards [hv] with n hn
  unfold openPathFlatLinearTiltDrift
  refine (norm_quadraticOpenInterpolatedPath_le_sum_abs (Real.sqrt_nonneg _) _).trans ?_
  have hL : (∑ i, |openPathFlatLinearTiltShift q (v n) i|) ≤ B * R :=
    (hInv (k n) (v n)).trans (mul_le_mul_of_nonneg_left hn hB.le)
  exact mul_le_mul_of_nonneg_left hL (Real.sqrt_nonneg _)

theorem tendsto_openPathFlatLinearTiltedPathLaw_scaledBrownian {q : ℝ}
    (hq : 1 / 4 ≤ q) (hq' : q ≤ 1 / 2)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (v : (n : ℕ) → Fin (k n + 1) → ℝ)
    {R : ℝ} (hv : ∀ᶠ n in atTop, (∑ i, |v n i|) ≤ R) :
    Tendsto (fun n ↦ openPathFlatLinearTiltedPathLaw q (v n)) atTop
      (𝓝 (poissonSwitchBrownianPathLaw.map (fun f ↦ quadraticRingBridgeScale q • f))) := by
  let P := poissonSwitchBrownianPathLaw.map (fun f ↦ quadraticRingBridgeScale q • f)
  have hP := tendsto_openPathFlatQuadraticPathLaw_scaledBrownian
    (by linarith only [hq] : 0 ≤ q) (by linarith only [hq'] : q < 1) k hk (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
  have hD : Tendsto (fun n ↦ diracProba (openPathFlatLinearTiltDrift q (v n))) atTop
      (𝓝 (diracProba 0)) := continuous_diracProba.continuousAt.tendsto.comp
    (tendsto_openPathFlatLinearTiltDrift_zero hq hq' k hk v hv)
  have hAdd : Continuous addOpenPathDrift := continuous_fst.add continuous_snd
  have h := (ProbabilityMeasure.continuous_map hAdd).continuousAt.tendsto.comp
    (ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hP.prodMk_nhds hD))
  change Tendsto (fun n ↦ openPathFlatLinearTiltedPathLaw q (v n)) atTop
    (𝓝 ((P.prod (diracProba 0)).map addOpenPathDrift)) at h
  have hEq : (P.prod (diracProba 0)).map addOpenPathDrift = P := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
    change ((P : Measure C(unitInterval, ℝ)).prod (Measure.dirac 0)).map addOpenPathDrift = _
    have hz : Measurable (fun x : C(unitInterval, ℝ) ↦ (x, (0 : C(unitInterval, ℝ)))) :=
      measurable_id.prodMk measurable_const
    rw [Measure.prod_dirac, Measure.map_map hAdd.measurable hz]
    change (P : Measure C(unitInterval, ℝ)).map (fun x ↦ x + 0) = P
    simp only [add_zero]
    exact Measure.map_id
  rwa [hEq] at h

end NHBandPoisson
