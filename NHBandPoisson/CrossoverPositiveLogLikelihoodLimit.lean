module

public import NHBandPoisson.CrossoverPositiveLikelihoodReadout
public import NHBandPoisson.CrossoverNormalizedDriverCubicJointLimit
public import NHBandPoisson.CrossoverStationaryQuarticLimit

/-! The exact logarithmic correction is independent of the limiting
closed state under the normalized quadratic reference. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

local notation "U[" k "," n "]" => GinibreHermitianComponent (k+1) → RingIncrements (n+1)
local notation "X[" k "]" => C(unitInterval,Fin k → ℝ) × C(unitInterval,Fin k → Fin k → ℂ)
local notation "Z[" k "," n "]" => Fin (n+1) → HermitianMatrixCoordinates (k+1)

set_option maxHeartbeats 8500000 in
theorem exists_tendsto_crossoverPositiveLogLikelihoodAndState_with_variance
    (k : ℕ) (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀) (hq₀' : q₀ ≤ 1-δ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hWide : Tendsto W atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤) :
    let μ n := (crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize
    let F n (u : U[k,l n]) := (-W n * ginibreFrameExactClosedRemainder (q n) u,
      crossoverClosedTangentStatePath (k+1) (l n) u)
    ∃ (σ : ℝ≥0) (Q : ProbabilityMeasure X[k+1]),
      (σ:ℝ)=crossoverPositiveWickVariance k q₀ ∧
      Tendsto (fun n ↦ (μ n).map (F n)) atTop (𝓝
        (((zeroMeanGaussianLaw σ).map (fun z : ℝ ↦ -Real.sqrt τ*z-τ*crossoverStationaryQuarticMean k q₀)).prod Q)) := by
  intro μ F
  have hq₁ : q₀ < 1 := by linarith only [hq₀',hδ]
  let J n := ginibreCyclicComplexRowCovariance (l n) (q n) (W n)
  let s n := Real.sqrt (W n)
  let T n := crossoverStandardizedClosedFrame k (l n) (W n)
  let C (n : ℕ) (z : Z[k,l n]) := crossoverCyclicFrameTaylorCoefficient (q n) 3 z / s n
  let D (n : ℕ) (z : Z[k,l n]) := crossoverCyclicFrameTaylorCoefficient (q n) 4 z / W n
  let S n := crossoverClosedTangentStatePath (k+1) (l n)
  let V (n : ℕ) (u : U[k,l n]) := (C n (T n u),S n u)
  let b := τ*crossoverStationaryQuarticMean k q₀
  let G (n : ℕ) (u : U[k,l n]) := (-C n (T n u)-b,S n u)
  have hT (n : ℕ) : Measurable (T n) := measurable_crossoverStandardizedClosedFrame _ _ _
  have hS (n : ℕ) : Measurable (S n) := measurable_crossoverClosedTangentStatePath _ _
  have hC (n : ℕ) : Measurable (C n) := (continuous_crossoverCyclicFrameTaylorCoefficient (q n)
    (by decide : 3<5)).measurable.div_const _
  have hD (n : ℕ) : Measurable (D n) := (continuous_crossoverCyclicFrameTaylorQuartic (q n)).measurable.div_const _
  have hV (n : ℕ) : Measurable (V n) := ((hC n).comp (hT n)).prodMk (hS n)
  have hG (n : ℕ) : Measurable (G n) := ((hC n).comp (hT n)).neg.sub_const b |>.prodMk (hS n)
  have hF (n : ℕ) : Measurable (F n) :=
    ((measurable_ginibreFrameExactClosedRemainder _).const_mul _).prodMk (hS n)
  obtain ⟨σ,Q,P,hVariance,hP,hP₀⟩ := exists_tendsto_crossoverNormalizedDriverCubicAndState_with_variance k q hq₀ hq₀'
    hδ hδ' hq hBulk hQL l hL W hW hWide hτ hRatio hFin
  let A := zeroMeanGaussianLaw σ
  let f (z : ℝ) := Real.sqrt τ*z
  let g (z : ℝ) := -z-b
  let g₀ (z : ℝ) := -Real.sqrt τ*z-b
  have hf : Measurable f := measurable_const.mul measurable_id
  have hg : Continuous g := continuous_id.neg.sub continuous_const
  have hVlim : Tendsto (fun n ↦ (μ n).map (V n)) atTop (𝓝 ((A.map f).prod Q)) := by
    refine hP₀.congr fun n ↦ ?_
    let u := crossoverDriverTangentReadout (k := k+1) (J n)
    have hu := measurePreserving_crossoverNormalizedDriverTangentReadout (hq n) hδ hδ' (hBulk n) (hW n)
      k (l n) (hFin n)
    apply ProbabilityMeasure.toMeasure_injective
    rw [hP n,ProbabilityMeasure.toMeasure_map, ← hu.map_eq,
      Measure.map_map (hV n) hu.measurable]
    congr 1
    funext p
    refine Prod.ext ?_ ?_
    · change crossoverDriverCubicScore (J n) (q n) (s n) (k+1) p / s n = C n (T n (u p))
      unfold crossoverDriverCubicScore crossoverFrameDriverShearHybrid C T crossoverStandardizedClosedFrame
      unfold u
      simp only [crossoverFrameCubicShearHybrid_full,ginibreFrameClosedTangentField_crossoverDriverTangentReadout]
      rfl
    · rfl
  have hBase : Tendsto (fun n ↦ (μ n).map (G n)) atTop (𝓝 ((A.map g₀).prod Q)) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hVlim (hg.prodMap continuous_id)
    rw [← ProbabilityMeasure.map_prod_map _ _ hg.measurable measurable_id,
      probabilityMeasure_map_comp _ hf hg.measurable,
      show Q.map id = Q from ProbabilityMeasure.toMeasure_injective Measure.map_id] at h
    rw [show g ∘ f = g₀ from funext fun z ↦ by unfold g f g₀; simp only [Function.comp_apply, neg_mul]] at h
    refine h.congr fun n ↦ ?_
    rw [probabilityMeasure_map_comp _ (hV n) (hg.measurable.prodMap measurable_id)]
    rfl
  have hTail (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n ↦ (μ n : Measure U[k,l n]).real
      {u | ε < dist (F n u) (G n u)}) atTop (𝓝 0) := by
    let a := ε/2
    let E n (z : Z[k,l n]) :=
      W n * (∑ i, ginibreFramePairRemainder (q n) ((s n)⁻¹ • z i,(s n)⁻¹ • z ((finRotate (l n+1)).symm i))) -
        (C n z+D n z)
    have ha : 0 < a := half_pos hε
    have hE (n : ℕ) : Measurable (E n) := by
      have hEval (i : Fin (l n+1)) : Measurable (fun z : Z[k,l n] ↦ (s n)⁻¹ • z i) :=
        (continuous_const_smul (s n)⁻¹).measurable.comp (measurable_pi_apply i)
      have hR (i : Fin (l n+1)) : Measurable (fun z : Z[k,l n] ↦
          ginibreFramePairRemainder (q n) ((s n)⁻¹ • z i,(s n)⁻¹ • z ((finRotate (l n+1)).symm i))) :=
        (measurable_ginibreFramePairRemainder _).comp
          ((hEval i).prodMk (hEval ((finRotate (l n+1)).symm i)))
      exact ((Finset.measurable_fun_sum _ fun i _ ↦ hR i).const_mul _).sub ((hC n).add (hD n))
    let A₁ n := {u : U[k,l n] | a < |E n (T n u)|}
    let A₂ n := {u : U[k,l n] | a < |D n (T n u)-b|}
    have h₁ : Tendsto (fun n ↦ (μ n : Measure _).real (A₁ n)) atTop (𝓝 0) := by
      have ht := tendsto_measureReal_crossoverFrameCubicQuarticReduction q hq₀ hq₁ hδ hδ'
        hq hBulk hQL l hL W hW hWide hτ hRatio k hFin ha
      refine ht.congr fun n ↦ ?_
      let t := {z : Z[k,l n] | a < |E n z|}
      have ht' : MeasurableSet t := measurableSet_lt measurable_const (continuous_abs.measurable.comp (hE n))
      change (((μ n : Measure _).map (T n)).real t) = _
      change _ = (μ n : Measure _).real ((T n) ⁻¹' t)
      rw [measureReal_def,measureReal_def,Measure.map_apply (hT n) ht']
    have h₂ : Tendsto (fun n ↦ (μ n : Measure _).real (A₂ n)) atTop (𝓝 0) := by
      have ht := tendsto_crossoverNormalizedQuadraticReadoutLaw_quartic_stationary q hq₀ hq₁ hδ hδ'
        hq hBulk hQL l hL W hW hWide hτ hRatio k hFin ha
      have ht' := (ENNReal.continuousAt_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).tendsto.comp ht
      simp only [ENNReal.toReal_zero] at ht'
      refine ht'.congr fun n ↦ ?_
      let e := ginibreFrameQuadraticReadoutEquiv (k+1) (l n)
      let t := {y : Fin (l n) → HermitianMatrixCoordinates (k+1) |
        a < |crossoverCyclicFrameTaylorCoefficient (q n) 4 (s n • ginibreFrameCloseCoordinates y) / W n-b|}
      have hZ : Measurable (fun y : Fin (l n) → HermitianMatrixCoordinates (k+1) ↦
          s n • ginibreFrameCloseCoordinates y) :=
        (continuous_const_smul (s n)).measurable.comp measurable_ginibreFrameCloseCoordinates
      have hm : MeasurableSet t := measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (((hD n).comp hZ).sub_const b))
      change (((μ n : Measure _).map e) t).toReal = (μ n : Measure _).real (A₂ n)
      rw [Measure.map_apply e.measurable hm,measureReal_def]
      rfl
    have hsum := h₁.add h₂
    rw [zero_add] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
    have hSub : {u | ε < dist (F n u) (G n u)} ⊆ A₁ n ∪ A₂ n := by
      intro u hu
      change ε < dist (F n u) (G n u) at hu
      have hEq : E n (T n u) = W n * ginibreFrameExactClosedRemainder (q n) u -
          (C n (T n u)+D n (T n u)) := by
        unfold E T crossoverStandardizedClosedFrame ginibreFrameExactClosedRemainder
        simp only [s,smul_smul,inv_mul_cancel₀ (Real.sqrt_pos.mpr (hW n)).ne',one_smul]
      have hNorm : dist (F n u) (G n u) ≤ |E n (T n u)| + |D n (T n u)-b| := by
        rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,Real.dist_eq]
        change |-W n * ginibreFrameExactClosedRemainder (q n) u - (-C n (T n u)-b)| ≤ _
        rw [show -W n * ginibreFrameExactClosedRemainder (q n) u - (-C n (T n u)-b) =
          -(E n (T n u)) - (D n (T n u)-b) by rw [hEq]; ring]
        exact (abs_sub _ _).trans_eq (by rw [abs_neg])
      by_contra h
      have hA : |E n (T n u)| ≤ a := le_of_not_gt (fun h' ↦ h (Or.inl h'))
      have hB : |D n (T n u)-b| ≤ a := le_of_not_gt (fun h' ↦ h (Or.inr h'))
      have hle := hNorm.trans (add_le_add hA hB)
      linarith only [hu,hle,show a = ε/2 from rfl]
    exact (measureReal_mono hSub).trans (measureReal_union_le _ _)
  exact ⟨σ,Q,hVariance,tendsto_probabilityMeasure_map_of_coupling_tail μ hG hF hBase hTail⟩

theorem exists_tendsto_crossoverPositiveLogLikelihoodAndState
    (k : ℕ) (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀) (hq₀' : q₀ ≤ 1-δ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hWide : Tendsto W atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤) :
    let μ n := (crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize
    let F n (u : U[k,l n]) := (-W n * ginibreFrameExactClosedRemainder (q n) u,
      crossoverClosedTangentStatePath (k+1) (l n) u)
    ∃ (σ : ℝ≥0) (Q : ProbabilityMeasure X[k+1]),
      Tendsto (fun n ↦ (μ n).map (F n)) atTop (𝓝
        (((zeroMeanGaussianLaw σ).map (fun z : ℝ ↦ -Real.sqrt τ*z-τ*crossoverStationaryQuarticMean k q₀)).prod Q)) := by
  intro μ F
  obtain ⟨σ,Q,_,h⟩ := exists_tendsto_crossoverPositiveLogLikelihoodAndState_with_variance k q hq₀ hq₀'
    hδ hδ' hq hBulk hQL l hL W hW hWide hτ hRatio hFin
  exact ⟨σ,Q,h⟩

end NHBandPoisson
