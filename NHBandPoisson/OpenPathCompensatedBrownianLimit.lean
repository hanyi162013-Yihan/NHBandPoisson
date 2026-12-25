module

public import NHBandPoisson.OpenPathCompensatedGibbsScaling
public import NHBandPoisson.OpenPathFlatBrownianLimit
public import NHBandPoisson.ObservationTotalVariationLimit

/-! At every length there is a width threshold such that the nonlinear
compensated paths along a growing chain converge to Brownian motion. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace NHBandPoisson

open PlanarPoissonSample

def openPathCompensatedGibbsPathLaw {n : ℕ} (q r W : ℝ)
    (H : (Fin (n + 1) → ℝ) → ℝ) (hH : Measurable H)
    (hI : Integrable (openPathCompensatedGibbsDensity q r W H)) : ProbabilityMeasure C(unitInterval, ℝ) :=
  (openPathCompensatedGibbsProbabilityLaw q r W H hH hI).map
    (quadraticOpenInterpolatedPath n (Real.sqrt (W / ((n + 1 : ℕ) : ℝ))) ∘ WithLp.toLp 2)

theorem openPathCompensatedGibbsPathLaw_eq_map_scaled {n : ℕ} (q r W : ℝ) (hW : 0 ≤ W)
    (H : (Fin (n + 1) → ℝ) → ℝ) (hH : Measurable H)
    (hI : Integrable (openPathCompensatedGibbsDensity q r W H)) :
    openPathCompensatedGibbsPathLaw q r W H hH hI =
      ((openPathCompensatedGibbsProbabilityLaw q r W H hH hI).map
        (fun x i ↦ Real.sqrt W * x i)).map
        (quadraticOpenInterpolatedPath n (Real.sqrt (1 / ((n + 1 : ℕ) : ℝ))) ∘ WithLp.toLp 2) := by
  let T := quadraticOpenInterpolatedPath n (Real.sqrt (1 / ((n + 1 : ℕ) : ℝ)))
  let e : (Fin (n + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) := MeasurableEquiv.toLp 2 _
  let s (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) := Real.sqrt W * x i
  have hs : Measurable s := Measurable.of_eval fun i ↦ (measurable_pi_apply i).const_mul _
  have hT : Measurable (T ∘ e) := T.continuous.measurable.comp e.measurable
  apply ProbabilityMeasure.toMeasure_injective
  unfold openPathCompensatedGibbsPathLaw
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
  change _ = ((openPathCompensatedGibbsProbabilityLaw q r W H hH hI : Measure (Fin (n + 1) → ℝ)).map s).map (T ∘ e)
  rw [Measure.map_map hT hs]
  congr 1
  funext x
  change quadraticOpenInterpolatedPath n (Real.sqrt (W / ((n + 1 : ℕ) : ℝ))) (e x) =
    T (Real.sqrt W • e x)
  rw [quadraticOpenInterpolatedPath_map_const_mul]
  have hScale : Real.sqrt (1 / ((n + 1 : ℕ) : ℝ)) * Real.sqrt W =
      Real.sqrt (W / ((n + 1 : ℕ) : ℝ)) := by
    rw [mul_comm, ← Real.sqrt_mul hW, mul_one_div]
  rw [hScale]

theorem tendsto_openPathInterpolatedLaw_of_tvDist {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (P : (n : ℕ) → ProbabilityMeasure (Fin (k n + 1) → ℝ))
    (hTV : Tendsto (fun n ↦ tvDist (P n : Measure (Fin (k n + 1) → ℝ))
      ((openPathFlatQuadraticIncrementLaw q 1 (k n)).map (fun x ↦ x.ofLp))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).map
      (quadraticOpenInterpolatedPath (k n) (Real.sqrt (1 / ((k n + 1 : ℕ) : ℝ))) ∘ WithLp.toLp 2))
      atTop (𝓝 (poissonSwitchBrownianPathLaw.map (fun f ↦ quadraticRingBridgeScale q • f))) := by
  let e (n : ℕ) : (Fin (k n + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (k n + 1)) := MeasurableEquiv.toLp 2 _
  let T (n : ℕ) := quadraticOpenInterpolatedPath (k n) (Real.sqrt (1 / ((k n + 1 : ℕ) : ℝ))) ∘ e n
  let G (n : ℕ) : ProbabilityMeasure (EuclideanSpace ℝ (Fin (k n + 1))) :=
    ⟨openPathFlatQuadraticIncrementLaw q 1 (k n), by unfold openPathFlatQuadraticIncrementLaw; infer_instance⟩
  let Q (n : ℕ) := (G n).map (e n).symm
  have hT (n : ℕ) : Measurable (T n) :=
    (quadraticOpenInterpolatedPath (k n) _).continuous.measurable.comp (e n).measurable
  have hQ (n : ℕ) : (Q n).map (T n) = openPathFlatQuadraticPathLaw q 1 (k n) := by
    apply ProbabilityMeasure.toMeasure_injective
    unfold Q
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map (hT n) (e n).symm.measurable]
    change (openPathFlatQuadraticIncrementLaw q 1 (k n)).map
      ((quadraticOpenInterpolatedPath (k n) (Real.sqrt (1 / ((k n + 1 : ℕ) : ℝ))) ∘ e n) ∘ (e n).symm) = _
    rw [Function.comp_assoc, MeasurableEquiv.self_comp_symm, Function.comp_id]
    rfl
  have hLim := (tendsto_openPathFlatQuadraticPathLaw_scaledBrownian hq hq' k hk
    (fun _ ↦ 1) (fun _ ↦ zero_lt_one)).congr fun n ↦ (hQ n).symm
  exact tendsto_probabilityMeasure_map_of_tvDist_tendsto_zero P Q T hT hTV hLim

/-- Each length admits a threshold on its width index. Any selection
above the thresholds eventually gives the same nonlinear path limit. -/
theorem exists_thresholds_tendsto_openPathCompensatedGibbsPathLaw_scaledBrownian
    {q r : ℝ} (hq : 0 ≤ q) (hq' : q < 2 / 3) (hr : 0 ≤ r) (hr' : r ≤ 2 / 3)
    (W : ℕ → ℕ → ℝ) (hW : ∀ n j, 1 ≤ W n j) (hWidth : ∀ n, Tendsto (W n) atTop atTop)
    (L : ℕ → ℝ) (hGap : ∀ n j, L n ≤ (openPathCoercivityConstant q / 2) * Real.sqrt (W n j))
    (H : (n : ℕ) → ℕ → (Fin (n + 1) → ℝ) → ℝ) (hH : ∀ n j, Measurable (H n j))
    (hLip : ∀ n j y, |H n j y - H n j 0| ≤ L n * ∑ i, |y i|) :
    let hI (n j : ℕ) :=
      integrable_openPathCompensatedGibbsDensity hq hq' hr hr' (hW n j) (hGap n j) (hH n j) (hLip n j)
    ∃ K : ℕ → ℕ, ∀ J : ℕ → ℕ, (∀ᶠ n in atTop, K n ≤ J n) →
      Tendsto (fun n ↦ openPathCompensatedGibbsPathLaw q r (W n (J n)) (H n (J n)) (hH n (J n)) (hI n (J n)))
        atTop (𝓝 (poissonSwitchBrownianPathLaw.map (fun f ↦ quadraticRingBridgeScale q • f))) := by
  intro hI
  let P (n j : ℕ) :=
    (openPathCompensatedGibbsProbabilityLaw q r (W n j) (H n j) (hH n j) (hI n j)).map
      (fun x i ↦ Real.sqrt (W n j) * x i)
  let D (n j : ℕ) := tvDist (P n j : Measure (Fin (n + 1) → ℝ))
    ((openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp))
  have hD (n : ℕ) : Tendsto (D n) atTop (𝓝 0) :=
    tendsto_tvDist_openPathCompensatedGibbsProbabilityLaw_map_scale hq hq' hr hr'
      (W n) (hW n) (hWidth n) (hGap n) (H n) (hH n) (hLip n)
  let a (n : ℕ) := (((n + 1 : ℕ) : ℝ))⁻¹
  have ha (n : ℕ) : 0 < a n := inv_pos.mpr (by positivity)
  choose K hK using fun n ↦ eventually_atTop.mp ((hD n).eventually (gt_mem_nhds (ha n)))
  refine ⟨K, fun J hJ ↦ ?_⟩
  have hna : Tendsto a atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n : ℕ ↦ Nat.le_succ n) tendsto_id))
  have hDJ : Tendsto (fun n ↦ D n (J n)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ tvDist_nonneg)
      (hJ.mono fun n hn ↦ (hK n (J n) hn).le) hna
  exact (tendsto_openPathInterpolatedLaw_of_tvDist hq (by linarith) id tendsto_id
    (fun n ↦ P n (J n)) hDJ).congr fun n ↦
    (openPathCompensatedGibbsPathLaw_eq_map_scaled q r (W n (J n))
      (zero_le_one.trans (hW n (J n))) (H n (J n)) (hH n (J n)) (hI n (J n))).symm

end NHBandPoisson
