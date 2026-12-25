module

public import NHBandPoisson.CrossoverMarkedDriverStateLimit

/-! The free Wick action stays independent of the closed path in the
limit, including after the exact positive quadratic normalization. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

namespace NHBandPoisson

local notation "X[" k "]" => C(unitInterval,Fin k → ℝ) × C(unitInterval,Fin k → Fin k → ℂ)
local notation "D[" n "," k "]" => CrossoverHierarchicalFrameDrivers n k

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 6500000 in
theorem exists_tendsto_crossoverNormalizedDriverCubicAndState_with_variance
    (k : ℕ) (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀) (hq₀' : q₀ ≤ 1-δ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hWide : Tendsto W atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤) :
    let K n := ginibreCyclicComplexRowCovariance (l n) (q n) (W n)
    let F n (p : D[l n,k+1]) :=
      (crossoverDriverCubicScore (K n) (q n) (Real.sqrt (W n)) (k+1) p / Real.sqrt (W n),
        crossoverClosedDriverStatePath (K n) p)
    ∃ (σ : ℝ≥0) (Q : ProbabilityMeasure X[k+1]) (P : ℕ → ProbabilityMeasure (ℝ × X[k+1])),
      (σ:ℝ)=crossoverPositiveWickVariance k q₀ ∧
      (∀ n, (P n : Measure (ℝ × X[k+1])) =
        (crossoverNormalizedQuadraticDriverLaw k (l n) (q n) (W n) (hFin n)).map (F n)) ∧
      Tendsto P atTop (𝓝 (((zeroMeanGaussianLaw σ).map (fun x : ℝ ↦ Real.sqrt τ*x)).prod Q)) := by
  intro K F
  let T := 3*τ/(2*(1-q₀))
  have hq₁ : q₀ < 1 := by linarith only [hq₀',hδ]
  let J := GinibreHermitianComponent (k+1)
  let c := Real.sqrt τ * crossoverOpenGaussianScale q₀
  have hc : 0 ≤ c := mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hcT : c^2 = T := by
    have hq' : 0 < 2*(1-q₀)/3 := by linarith
    dsimp only [c, T, crossoverOpenGaussianScale]
    rw [mul_pow, inv_pow, Real.sq_sqrt hτ.le, Real.sq_sqrt hq'.le]
    have hqN : 1-q₀ ≠ 0 := sub_ne_zero.mpr hq₁.ne'
    field_simp
  let μ n := crossoverHierarchicalFrameDriverProbability (l n) (q n) (W n) (k+1)
  let s n := Real.sqrt (W n)
  let A n := crossoverDriverWickActionWithFreeOpenPath (k := k) (K n) (q n) (W n)
  let w n (p : D[l n,k+1]) := (A n p).1
  let V n := crossoverFreeDriverPath (l n) (k+1) (K n)
  let Y n := crossoverClosedDriverStatePath (K n) (k := k+1)
  let I n (p : D[l n,k+1]) := (w n p,p)
  let ρ n := (μ n).map (I n)
  have hA (n : ℕ) : Measurable (A n) := measurable_crossoverDriverWickActionWithFreeOpenPath _ _ _
  have hI (n : ℕ) : Measurable (I n) := (hA n).fst.prodMk measurable_id
  have hY (n : ℕ) : Measurable (Y n) := measurable_crossoverClosedDriverStatePath _
  obtain ⟨σ,hVariance,hFree⟩ := exists_tendsto_crossoverDriverWickActionWithFreeOpenPath_with_variance k hδ hδ' hq₀ hq₀'
    q hQL (Eventually.of_forall fun n ↦ ⟨hq n,hBulk n⟩) l hL W hW
    (by simpa only [Nat.cast_add,Nat.cast_one] using hRatio)
  let G := (zeroMeanGaussianLaw σ).map (fun x : ℝ ↦ Real.sqrt τ*x)
  have hFree' : Tendsto (fun n ↦ (μ n).map (A n)) atTop (𝓝 (G.prod (crossoverBrownianFramePaths (k+1) T))) := by
    change Tendsto (fun n ↦ (μ n).map (A n)) atTop
      (𝓝 (G.prod ((crossoverUnitBrownianOpenPathProductLaw J).map (fun v : J → C(unitInterval,ℝ) ↦ c • v)))) at hFree
    rw [map_crossoverUnitBrownianOpenPathProductLaw_smul J hc,hcT] at hFree
    exact hFree
  have hMarg (n : ℕ) : (ρ n).map Prod.snd = μ n := by
    change ((μ n).map (I n)).map Prod.snd = _
    rw [probabilityMeasure_map_comp _ (hI n) measurable_snd]
    exact ProbabilityMeasure.toMeasure_injective Measure.map_id
  have hJoint : Tendsto (fun n ↦ (ρ n).map (Prod.map id (V n))) atTop
      (𝓝 (G.prod (crossoverBrownianFramePaths (k+1) T))) := by
    refine hFree'.congr fun n ↦ ?_
    change (μ n).map (A n) = ((μ n).map (I n)).map (Prod.map id (V n))
    rw [probabilityMeasure_map_comp _ (hI n) (measurable_id.prodMap (measurable_crossoverFreeDriverPath _ _ _))]
    rfl
  obtain ⟨Q,hQ₀,hClosed⟩ := exists_tendsto_crossoverMarkedClosedStateAndReturn q hq₀ hq₁ hδ hδ'
    hq hBulk hQL l hL W hW hτ hRatio k ρ G hMarg hJoint
  let f n (p : D[l n,k+1]) := (w n p,Y n p)
  have hf (n : ℕ) : Measurable (f n) := (hA n).fst.prodMk (hY n)
  let a := (MeasurableEquiv.prodAssoc : (ℝ × X[k+1]) × ℝ ≃ᵐ ℝ × (X[k+1] × ℝ)).symm
  have ha : Continuous a := (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
  have hRead : Tendsto (fun n ↦ crossoverDriverReturnReadout (q n) (W n) (f n)) atTop
      (𝓝 (crossoverMarkedReturnProduct G Q)) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hClosed ha
    refine h.congr fun n ↦ ?_
    let z := crossoverDriverClosedStateWithReturn (l n) (k+1) (q n) (W n)
    have hz : Measurable z := measurable_crossoverDriverClosedStateWithReturn _ _ _ _
    change (((μ n).map (I n)).map (Prod.map id z)).map a = crossoverDriverReturnReadout (q n) (W n) (f n)
    rw [probabilityMeasure_map_comp _ (measurable_id.prodMap hz) a.measurable,
      probabilityMeasure_map_comp _ (hI n) (a.measurable.comp (measurable_id.prodMap hz))]
    rfl
  have hR := hRatio.eventually_le_const (show τ < τ+1 by linarith)
  let B n := crossoverDriverReturnReadout (q n) (W n) (f n)
  obtain ⟨C,hC⟩ := exists_crossoverDriverReturnReadout_moment_bound (H := τ+1) hδ hδ' (k+1) 2
  have hMom : ∀ᶠ n in atTop, Integrable (fun p : (ℝ × X[k+1]) × ℝ ↦ p.2^2)
      (B n : Measure ((ℝ × X[k+1]) × ℝ)) ∧ (∫ p : (ℝ × X[k+1]) × ℝ, p.2^2 ∂(B n : Measure _)) ≤ C := by
    filter_upwards [hR] with n hn
    exact hC (hq n) (hBulk n) (hW n) hn (hf n)
  have hI₀ : Integrable (Prod.snd : (ℝ × X[k+1]) × ℝ → ℝ)
      (crossoverMarkedReturnProduct G Q : Measure ((ℝ × X[k+1]) × ℝ)) := by
    have h := (integrable_and_tendsto_crossoverReturnWeightedTest hRead hMom
      (BoundedContinuousFunction.const (ℝ × X[k+1]) (1:ℂ))).1
    simp only [BoundedContinuousFunction.const_apply,mul_one] at h
    exact h.re
  have hQ : Integrable (Prod.snd : X[k+1] × ℝ → ℝ) (Q : Measure (X[k+1] × ℝ)) := by
    change Integrable (Prod.snd : (ℝ × X[k+1]) × ℝ → ℝ)
      (((G : Measure ℝ).prod (Q : Measure (X[k+1] × ℝ))).map a) at hI₀
    have h := (integrable_map_measure measurable_snd.aestronglyMeasurable a.measurable.aemeasurable).mp hI₀
    exact ((measurePreserving_snd (μ := (G : Measure ℝ)) (ν := (Q : Measure (X[k+1] × ℝ)))).integrable_comp
      measurable_snd.aestronglyMeasurable).mp h
  obtain ⟨P,hP,hPLim⟩ := tendsto_normalized_crossoverDriverReturnReadout_marked k l q W hδ hδ' hq hBulk hW hR
    hFin f hf G Q hQ hQ₀ hRead
  let μ' n := crossoverNormalizedQuadraticDriverLaw k (l n) (q n) (W n) (hFin n)
  let N (n : ℕ) : ProbabilityMeasure D[l n,k+1] := ⟨μ' n,by
    constructor
    have h := measurePreserving_crossoverNormalizedQuadraticDriverLaw (hq n) hδ hδ' (hBulk n)
      (hW n) k (l n) (hFin n)
    have he := h.measure_preimage (s := Set.univ) MeasurableSet.univ.nullMeasurableSet
    simpa only [preimage_univ, measure_univ] using he⟩
  have hWick : Tendsto (fun n ↦ (N n).map (f n)) atTop
      (𝓝 (G.prod (crossoverFiniteReturnWeightedProjection Q hQ).normalize)) :=
    hPLim.congr (fun n ↦ ProbabilityMeasure.toMeasure_injective (hP n))
  have hF (n : ℕ) : Measurable (F n) :=
    ((measurable_crossoverDriverCubicScore _ _ _ _).div_const _).prodMk (hY n)
  have hClose (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n ↦ (N n : Measure _).real
      {p | ε < dist (F n p) (f n p)}) atTop (𝓝 0) := by
    have hD := tendsto_measure_crossoverNormalizedDriverCubicWickDifference q hq₀ hq₁
      hδ hδ' hq hBulk hQL l hL W hW hWide hτ hRatio k hFin hε
    have hE := (ENNReal.continuousAt_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).tendsto.comp hD
    simp only [ENNReal.toReal_zero] at hE
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro p hp
    change ε < dist (F n p) (f n p) at hp
    change ε ≤ ‖crossoverDriverCubicWickDifference (K n) (q n) (s n) p‖
    have he : (crossoverDriverCubicWickDifference (K n) (q n) (s n) p).re =
        (F n p).1 - (f n p).1 := by
      simp only [F,f,w,A,s,crossoverDriverCubicWickDifference,
        crossoverDriverWickActionWithFreeOpenPath,crossoverDriverCubicScore,crossoverFrameDriverShearHybrid,
        crossoverFrameCubicShearHybrid_full,Complex.div_ofReal_re,Complex.sub_re,Complex.ofReal_re]
      ring
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, ← he] at hp
    exact hp.le.trans (Complex.abs_re_le_norm _)
  exact ⟨σ, _, fun n ↦ (N n).map (F n), hVariance, fun _ ↦ rfl,
    tendsto_probabilityMeasure_map_of_coupling_tail N hf hF hWick hClose⟩

theorem exists_tendsto_crossoverNormalizedDriverCubicAndState
    (k : ℕ) (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀) (hq₀' : q₀ ≤ 1-δ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hWide : Tendsto W atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤) :
    let K n := ginibreCyclicComplexRowCovariance (l n) (q n) (W n)
    let F n (p : D[l n,k+1]) :=
      (crossoverDriverCubicScore (K n) (q n) (Real.sqrt (W n)) (k+1) p / Real.sqrt (W n),
        crossoverClosedDriverStatePath (K n) p)
    ∃ (σ : ℝ≥0) (Q : ProbabilityMeasure X[k+1]) (P : ℕ → ProbabilityMeasure (ℝ × X[k+1])),
      (∀ n, (P n : Measure (ℝ × X[k+1])) =
        (crossoverNormalizedQuadraticDriverLaw k (l n) (q n) (W n) (hFin n)).map (F n)) ∧
      Tendsto P atTop (𝓝 (((zeroMeanGaussianLaw σ).map (fun x : ℝ ↦ Real.sqrt τ*x)).prod Q)) := by
  intro K F
  obtain ⟨σ,Q,P,_,hP,h⟩ := exists_tendsto_crossoverNormalizedDriverCubicAndState_with_variance k q hq₀ hq₀'
    hδ hδ' hq hBulk hQL l hL W hW hWide hτ hRatio hFin
  exact ⟨σ,Q,P,hP,h⟩

end NHBandPoisson
