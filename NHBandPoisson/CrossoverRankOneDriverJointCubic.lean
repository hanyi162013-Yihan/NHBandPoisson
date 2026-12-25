module

public import NHBandPoisson.CrossoverClosedDriverLogPath
public import NHBandPoisson.CrossoverRankOneQuadraticStateLimit

/-! At rank one the cubic action and the full closed quadratic state
have independent limits under the normalized positive quadratic law. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology NNReal ENNReal

namespace NHBandPoisson

local notation "B" => C(unitInterval,ℝ)
local notation "X" => C(unitInterval,Fin 1 → ℝ) × C(unitInterval,Fin 1 → Fin 1 → ℂ)
local notation "K" => GinibreHermitianComponent 1

theorem crossoverNormalizedQuadraticDriverLaw_rankOne (n : ℕ) (q W : ℝ)
    (hFin : ginibreFrameQuadraticTangentMeasure 0 n q W univ < ⊤) :
    crossoverNormalizedQuadraticDriverLaw 0 n q W hFin = crossoverHierarchicalFrameDriverLaw n q W 1 := by
  let A := crossoverQuadraticFrameArrayMeasure 0 n q W hFin
  have hMass : A.mass = 1 := by
    apply ENNReal.coe_injective
    rw [FiniteMeasure.ennreal_mass]
    change ginibreFrameQuadraticTangentMeasure 0 n q W univ = (1:ℝ≥0∞)
    rw [ginibreFrameQuadraticTangentMeasure_rankOne, measure_univ]
  have hWeight : ginibreFrameHierarchicalDensity n q W 1 ∘
      crossoverClosedDriverFrame (ginibreCyclicComplexRowCovariance n q W) = 1 := by
    funext x
    change ginibreFrameHierarchicalDensity n q W 1
      (crossoverClosedDriverFrame (ginibreCyclicComplexRowCovariance n q W) x) = _
    rw [← ofReal_crossoverDriverReturnWeight, crossoverDriverReturnWeight_rankOne]
    simp
  unfold crossoverNormalizedQuadraticDriverLaw
  change A.mass⁻¹ • (crossoverHierarchicalFrameDriverLaw n q W 1).withDensity _ = _
  rw [hMass, inv_one, one_smul, hWeight, withDensity_one]

theorem crossoverClosedDriverStatePath_rankOne {n : ℕ}
    (J : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (p : CrossoverHierarchicalFrameDrivers n 1) :
    let f := crossoverFreeFrameOpenPath 1 (crossoverHierarchicalFrameDriverReadout J 1 p).2 (.inl 0)
    let b := (1/2:ℝ) • unitIntervalBridge f
    crossoverClosedDriverStatePath J p =
      (crossoverRankOneLogVector b, crossoverPathResample n (crossoverRankOnePositivePath b)) := by
  intro f b
  let x := (ginibreFrameQuadraticReadoutEquiv 1 n).symm (crossoverClosedDriverFrame J p)
  change crossoverClosedTangentStatePath 1 n x = _
  have hB : ringIncrementPathReadout (n+1) (1/2) (x (.inl 0)) = b := by
    ext t
    exact crossoverClosedDriverStatePath_logDiag J p 0 t
  rw [crossoverClosedTangentStatePath_rankOne, hB]

set_option maxHeartbeats 11000000 in
theorem exists_tendsto_crossoverRankOneDriverCubicAndState
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀) (hq₀' : q₀ ≤ 1 - δ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hWide : Tendsto W atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure 0 (l n) (q n) (W n) univ < ⊤) :
    let J n := ginibreCyclicComplexRowCovariance (l n) (q n) (W n)
    let c := Real.sqrt τ * crossoverOpenGaussianScale q₀
    let A (f : K → B) := (1/2:ℝ) • unitIntervalBridge (c • f (.inl 0))
    let T (f : K → B) := (crossoverRankOneLogVector (A f), crossoverRankOnePositivePath (A f))
    let F n (x : CrossoverHierarchicalFrameDrivers (l n) 1) :=
      (crossoverDriverCubicScore (J n) (q n) (Real.sqrt (W n)) 1 x / Real.sqrt (W n),
        crossoverClosedDriverStatePath (J n) x)
    ∃ (σ : ℝ≥0) (P : ℕ → ProbabilityMeasure (ℝ × X)),
      (∀ n, (P n : Measure (ℝ × X)) = (crossoverNormalizedQuadraticDriverLaw 0 (l n) (q n) (W n)
        (hFin n)).map (F n)) ∧
      Tendsto P atTop (𝓝 (((zeroMeanGaussianLaw σ).map (fun x : ℝ ↦ Real.sqrt τ * x)).prod
        ((crossoverUnitBrownianOpenPathProductLaw K).map T))) := by
  intro J c A T F
  let μ n := crossoverHierarchicalFrameDriverProbability (l n) (q n) (W n) 1
  let s n := Real.sqrt (W n)
  let f n := crossoverDriverWickActionWithFreeOpenPath (k := 0) (J n) (q n) (W n)
  let b (v : K → B) := (1/2:ℝ) • unitIntervalBridge (v (.inl 0))
  let g (n : ℕ) (v : K → B) :=
    (crossoverRankOneLogVector (b v), crossoverPathResample (l n) (crossoverRankOnePositivePath (b v)))
  let g₀ (v : K → B) := (crossoverRankOneLogVector (b v), crossoverRankOnePositivePath (b v))
  have hEval : Continuous (fun v : K → B ↦ v (.inl 0)) := continuous_apply (Sum.inl 0 : K)
  have hb : Continuous b := (continuous_unitIntervalBridge.comp hEval).const_smul (1/2:ℝ)
  have hg (n : ℕ) : Continuous (g n) := (continuous_crossoverRankOneLogVector.comp hb).prodMk
    ((continuous_crossoverPathResample _).comp (continuous_crossoverRankOnePositivePath.comp hb))
  have hg₀ : Continuous g₀ := (continuous_crossoverRankOneLogVector.comp hb).prodMk
    (continuous_crossoverRankOnePositivePath.comp hb)
  have hf (n : ℕ) : Measurable (f n) := measurable_crossoverDriverWickActionWithFreeOpenPath _ _ _
  obtain ⟨σ, h⟩ := exists_tendsto_crossoverDriverWickActionWithFreeOpenPath 0 hδ hδ' hq₀ hq₀'
    q hQL (Eventually.of_forall fun n ↦ ⟨hq n, hBulk n⟩) l hL W hW (by simpa using hRatio)
  let G := (zeroMeanGaussianLaw σ).map (fun x : ℝ ↦ Real.sqrt τ * x)
  let Q := crossoverUnitBrownianOpenPathProductLaw K
  have hStart : Tendsto (fun n ↦ (μ n).map (f n)) atTop
      (𝓝 (G.prod (Q.map (fun v : K → B ↦ c • v)))) := h
  have hP := tendsto_probabilityMeasure_map_of_varying_readout hStart
    (fun n ↦ Prod.map (id : ℝ → ℝ) (g n))
    (fun n ↦ measurable_id.prodMap (hg n).measurable) (Prod.map id g₀)
    (continuous_id.prodMap hg₀) (fun ψ hψ x x₀ hZ ↦ by
      have hMark : Tendsto (fun n ↦ (x n).1) atTop (𝓝 x₀.1) :=
        continuous_fst.continuousAt.tendsto.comp hZ
      have hPath : Tendsto (fun n ↦ (x n).2) atTop (𝓝 x₀.2) :=
        continuous_snd.continuousAt.tendsto.comp hZ
      exact hMark.prodMk_nhds (((continuous_crossoverRankOneLogVector.comp hb).continuousAt.tendsto.comp
        hPath).prodMk_nhds (tendsto_crossoverPathResample_of_tendsto (l ∘ ψ) (hL.comp hψ)
          ((continuous_crossoverRankOnePositivePath.comp hb).continuousAt.tendsto.comp hPath))))
  let Y (n : ℕ) (x : CrossoverHierarchicalFrameDrivers (l n) 1) :=
    ((f n x).1, crossoverClosedDriverStatePath (J n) x)
  have hG₀ : (G.prod (Q.map (fun v : K → B ↦ c • v))).map (Prod.map id g₀) = G.prod (Q.map T) := by
    rw [← ProbabilityMeasure.map_prod_map _ _ measurable_id hg₀.measurable,
      show G.map id = G from ProbabilityMeasure.toMeasure_injective Measure.map_id]
    congr 1
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map hg₀.measurable (continuous_const_smul c).measurable
  have hY : Tendsto (fun n ↦ (μ n).map (Y n)) atTop (𝓝 (G.prod (Q.map T))) := by
    change Tendsto _ atTop (𝓝 ((G.prod (Q.map (fun v : K → B ↦ c • v))).map (Prod.map id g₀))) at hP
    rw [hG₀] at hP
    refine hP.congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (measurable_id.prodMap (hg n).measurable) (hf n)]
    congr 1
    funext x
    exact Prod.ext rfl (crossoverClosedDriverStatePath_rankOne (J n) x).symm
  have hYm (n : ℕ) : Measurable (Y n) :=
    ((hf n).fst).prodMk (measurable_crossoverClosedDriverStatePath _)
  have hF (n : ℕ) : Measurable (F n) :=
    ((measurable_crossoverDriverCubicScore _ _ _ _).div_const _).prodMk (measurable_crossoverClosedDriverStatePath _)
  have hClose (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n ↦ (μ n : Measure _).real
      {x | ε < dist (F n x) (Y n x)}) atTop (𝓝 0) := by
    have hD := tendsto_measure_crossoverNormalizedDriverCubicWickDifference q hq₀
      (by linarith only [hδ, hq₀']) hδ hδ' hq hBulk hQL l hL W hW hWide hτ hRatio 0 hFin hε
    simp only [crossoverNormalizedQuadraticDriverLaw_rankOne] at hD
    have hE := (ENNReal.continuousAt_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).tendsto.comp hD
    simp only [ENNReal.toReal_zero] at hE
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro x hx
    change ε < dist (F n x) (Y n x) at hx
    change ε ≤ ‖crossoverDriverCubicWickDifference (J n) (q n) (s n) x‖
    have he : (crossoverDriverCubicWickDifference (J n) (q n) (s n) x).re =
        (F n x).1 - (Y n x).1 := by
      simp only [F, Y, f, s, crossoverDriverCubicWickDifference,
        crossoverDriverWickActionWithFreeOpenPath, crossoverDriverCubicScore, crossoverFrameDriverShearHybrid,
        crossoverFrameCubicShearHybrid_full, Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re]
      ring
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, ← he] at hx
    exact hx.le.trans (Complex.abs_re_le_norm _)
  refine ⟨σ, fun n ↦ (μ n).map (F n), ?_, tendsto_probabilityMeasure_map_of_coupling_tail μ hYm hF hY hClose⟩
  intro n
  rw [crossoverNormalizedQuadraticDriverLaw_rankOne]
  rfl

end NHBandPoisson
