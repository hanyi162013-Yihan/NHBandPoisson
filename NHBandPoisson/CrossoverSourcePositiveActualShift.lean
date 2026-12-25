module

public import NHBandPoisson.CrossoverSourcePositiveShiftedEnvelope
public import NHBandPoisson.CrossoverSourcePositiveQuarticMoment
public import NHBandPoisson.CrossoverSourceWeightedUpperExponential

/-! The full translated microscopic positive source exponential is
replaced in weighted mean by the normalized continuum Gram source. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology ENNReal

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "U[" k "," l "]" => (GinibreHermitianComponent k → RingIncrements (l+1))

set_option maxHeartbeats 8400000 in
theorem tendsto_measureReal_crossoverSourcePositive_shiftedExponent_gt
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hWide : Tendsto W atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (k : ℕ) (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤)
    (T : M[k+1]) (hT : T.trace = 0) (a : ℕ → ℂ) (ha : ∀ᶠ n in atTop, ‖a n‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    let μ (n : ℕ) := ((crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize :
      Measure U[k+1,l n])
    Tendsto (fun n ↦ (μ n).real {u | ε < |crossoverSourcePositiveShiftedExponent (W n) (a n) T u+
      crossoverSourcePositiveContinuumCost T (crossoverClosedTangentStatePath (k+1) (l n) u)|}) atTop (𝓝 0) := by
  intro μ
  let A (n : ℕ) := (crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize
  let : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (A n : Measure U[k+1,l n]))
  let e (n : ℕ) := (Real.sqrt (W n*(l n+1:ℝ)))⁻¹
  let c (n : ℕ) := (((2*W n*e n:ℝ):ℂ))*a n
  have hScale : Tendsto (fun n ↦ W n*e n) atTop (𝓝 (Real.sqrt τ)⁻¹) := by
    have h := (tendsto_crossoverSource_microscopic_scales 0 (fun n ↦ (l n+1:ℝ)) W
      (fun _ ↦ by positivity) hW hWide hτ hRatio).1
    simpa only [Nat.cast_zero,sub_zero] using h
  let B := (Real.sqrt τ)⁻¹+1
  have hB : 0 < B := by unfold B; positivity
  have hC : ∀ᶠ n in atTop, ‖c n‖ ≤ 2*B := by
    filter_upwards [ha,hScale.eventually_le_const (lt_add_of_pos_right _ zero_lt_one)] with n hn hWn
    have hE : 0 ≤ e n := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hZ : 0 ≤ 2*W n*e n := mul_nonneg (mul_nonneg (by norm_num) (hW n).le) hE
    unfold c
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hZ,mul_assoc (2:ℝ) (W n) (e n)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hWn (by norm_num)) hn (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  let f (n : ℕ) (u : U[k+1,l n]) := crossoverSourcePositiveFiniteCost (W n) T u
  let g (n : ℕ) (u : U[k+1,l n]) := crossoverSourcePositiveContinuumCost T (crossoverClosedTangentStatePath (k+1) (l n) u)
  let z (n : ℕ) (u : U[k+1,l n]) := (c n*crossoverSourcePositiveMixedPairing T u).re
  have hD (n : ℕ) (u : U[k+1,l n]) : crossoverSourcePositiveShiftedExponent (W n) (a n) T u = -f n u-z n u := by
    rw [crossoverSourcePositiveShiftedExponent_eq _ _ _ hT,ginibreRingPhysicalSchurMixedError_eq_crossoverSourcePositiveMixedPairing _ _ _ hT]
    unfold f z c
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
    ring
  have hP := tendsto_measureReal_crossoverSourcePositive_mixedPairing_gt q hq₀ hδ hδ' hq hBulk hQL l hL W hW hWide
    hτ hRatio k hFin T hT c (2*B) (by positivity) hC (half_pos hε)
  have hQ := tendsto_measureReal_crossoverSourcePositive_actualCost_gt q hq₀ hδ hδ' hq hBulk hQL l hL W hW hWide
    hτ hRatio k hFin T (half_pos hε)
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ ?_)
    (by simpa only [zero_add] using hP.add hQ)
  let E : Set U[k+1,l n] := {u | ε/2 < |z n u|}
  let F : Set U[k+1,l n] := {u | ε/2 < |f n u-g n u|}
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_union_le (μ := μ n) E F)
  intro u hu
  by_contra h
  have hz : |z n u| ≤ ε/2 := le_of_not_gt fun hu ↦ h (Or.inl hu)
  have hf : |f n u-g n u| ≤ ε/2 := le_of_not_gt fun hu ↦ h (Or.inr hu)
  have he : crossoverSourcePositiveShiftedExponent (W n) (a n) T u+g n u = -(f n u-g n u)-z n u := by rw [hD]; ring
  have hNorm : |crossoverSourcePositiveShiftedExponent (W n) (a n) T u+g n u| ≤ ε := by
    rw [he]
    exact (abs_sub _ _).trans (by rw [abs_neg]; linarith only [hf,hz])
  exact (not_lt_of_ge hNorm) hu

set_option maxHeartbeats 10800000 in
theorem exists_integrableOn_and_tendsto_crossoverSourcePositive_shiftedSource_sub_zero_all_sources
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hWide : Tendsto W atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (k : ℕ) (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤)
    (a : ℕ → ℂ) (ha : ∀ᶠ n in atTop, ‖a n‖ ≤ 1) :
    let μ (n : ℕ) := ((crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize :
      Measure U[k+1,l n])
    let f (n : ℕ) (u : U[k+1,l n]) := Real.exp (-W n*ginibreFrameExactClosedRemainder (q n) u)
    ∃ η₀ > 0, ∀ η > 0, η ≤ η₀ → ∀ (T : M[k+1]), T.trace = 0 →
      let F (n : ℕ) (u : U[k+1,l n]) := crossoverSourcePositiveShiftedExponent (W n) (a n) T u
      let G (n : ℕ) (u : U[k+1,l n]) := -crossoverSourcePositiveContinuumCost T (crossoverClosedTangentStatePath (k+1) (l n) u)
      (∀ᶠ n in atTop, IntegrableOn (f n) (ginibreFrameClippingBox η) (μ n) ∧
        IntegrableOn (fun u ↦ f n u*|Real.exp (F n u)-Real.exp (G n u)|) (ginibreFrameClippingBox η) (μ n)) ∧
      Tendsto (fun n ↦ ∫ u in ginibreFrameClippingBox η, f n u*|Real.exp (F n u)-Real.exp (G n u)| ∂μ n) atTop (𝓝 0) := by
  intro μ f
  let A (n : ℕ) := (crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize
  let : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (A n : Measure U[k+1,l n]))
  have hq₀' : q₀ < 1 := by
    have h := le_of_tendsto hQL (.of_forall hBulk)
    linarith
  obtain ⟨A₀,hA₀,hUpper⟩ := exists_crossoverSourcePositiveShiftedExponent_upper k
  obtain ⟨r,C,hr,hC,hQuartic⟩ := exists_eventually_lintegral_crossoverSourcePositive_normalizedQuartic_le q hq₀ hq₀' hδ hδ'
    hq hBulk hQL l hL W hW hτ hRatio (show 0 ≤ 4*A₀ by positivity) k hFin
  obtain ⟨r',B,hr',hB,hSq₀⟩ := exists_lintegral_crossoverNormalizedQuadraticCutoffLikelihood_le
    q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ hRatio k 2 hFin
  let p := Real.sqrt (Fintype.card (GinibreHermitianComponent (k+1)):ℝ)+1
  have hp : 0 < p := by unfold p; positivity
  let η₀ := min r (min r' (1/(160*p)))
  have hη₀ : 0 < η₀ := lt_min hr (lt_min hr' (by positivity))
  refine ⟨η₀,hη₀,?_⟩
  intro η hη hCut T hT F G
  have hF (n : ℕ) : Measurable (F n) := measurable_crossoverSourcePositiveShiftedExponent _ _ _ hT
  have hG (n : ℕ) : Measurable (G n) := ((continuous_crossoverSourcePositiveContinuumCost T).measurable.comp
    (measurable_crossoverClosedTangentStatePath _ _)).neg
  have hG₀ (n : ℕ) (u : U[k+1,l n]) : G n u ≤ 0 := neg_nonpos.mpr (crossoverSourcePositiveContinuumCost_nonneg _ _)
  let E (n : ℕ) : Set U[k+1,l n] := ginibreFrameClippingBox η
  let w (n : ℕ) := (E n).indicator (f n)
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_ginibreFrameClippingBox η
  have hw (n : ℕ) : Measurable (w n) := (((measurable_ginibreFrameExactClosedRemainder _).const_mul _).exp).indicator (hE n)
  have hw₀ (n : ℕ) (u : U[k+1,l n]) : 0 ≤ w n u := by by_cases hu : u ∈ E n <;> simp [w, hu, f,Real.exp_nonneg]
  have hSq : ∀ᶠ n in atTop, Integrable (fun u ↦ (w n u)^2) (μ n) ∧ (∫ u, (w n u)^2 ∂μ n) ≤ B := by
    filter_upwards [hSq₀ hη (hCut.trans ((min_le_right _ _).trans (min_le_left _ _)))] with n hn
    have hEq (u : U[k+1,l n]) : ENNReal.ofReal ((w n u)^2) = (E n).indicator (fun u ↦
        ENNReal.ofReal (Real.exp (-(2:ℝ)*W n*ginibreFrameExactClosedRemainder (q n) u))) u := by
      by_cases hu : u ∈ E n
      · simp only [w,Set.indicator_of_mem hu,f,pow_two,← Real.exp_add]
        congr 2
        ring
      · simp [w, hu]
    have hInt : (∫⁻ u, ENNReal.ofReal ((w n u)^2) ∂μ n) ≤ ENNReal.ofReal B := by
      simp_rw [hEq]
      rw [lintegral_indicator (hE n)]
      exact hn
    have h := integrable_nonneg_le_toReal_of_lintegral_ofReal_le ((hw n).pow_const 2)
      (fun _ ↦ sq_nonneg _) ENNReal.ofReal_ne_top hInt
    exact ⟨h.1,h.2.trans_eq (ENNReal.toReal_ofReal hB.le)⟩
  have hMom : ∀ᶠ n in atTop, (∫⁻ x in E n, ENNReal.ofReal (Real.exp (4*F n x)) ∂μ n) ≤ ENNReal.ofReal C := by
    filter_upwards [hQuartic η hη (hCut.trans (min_le_left _ _)),ha] with n hn haₙ
    refine (setLIntegral_mono' (hE n) fun u hu ↦ ?_).trans hn
    have hSize (i : Fin (l n+1)) : ginibreFrameCoordinateSize (ginibreFrameClosedTangentField u i) ≤ 1/160 := by
      refine (ginibreFrameCoordinateSize_le_clipping hη.le u hu i).trans ?_
      have h₁ : Real.sqrt (Fintype.card (GinibreHermitianComponent (k+1)):ℝ) ≤ p := le_add_of_nonneg_right zero_le_one
      have h₂ : η ≤ 1/(160*p) := hCut.trans ((min_le_right _ _).trans (min_le_right _ _))
      exact (mul_le_mul h₁ h₂ hη.le hp.le).trans_eq (by field_simp [hp.ne'])
    have h := hUpper (hW n) (a n) haₙ T hT u hSize
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ (4:ℝ))).trans_eq (by ring)
  have hProb : ∀ ε > 0, Tendsto (fun n ↦ (μ n).real {u | u ∈ E n ∧ ε < |F n u-G n u|}) atTop (𝓝 0) := by
    intro ε hε
    have h := tendsto_measureReal_crossoverSourcePositive_shiftedExponent_gt q hq₀ hδ hδ' hq hBulk hQL l hL
      W hW hWide hτ hRatio k hFin T hT a ha hε
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ measureReal_mono ?_ (measure_ne_top _ _)) h
    exact fun u hu ↦ by simpa only [F,G,sub_neg_eq_add,Set.mem_ofPred_eq] using hu.2
  have h := eventually_integrable_and_tendsto_crossoverSource_weighted_real_exp_sub_zero μ w hw hw₀ E hE F G hF hG hG₀
    hB.le hC.le hSq hMom hProb
  have hEq (n : ℕ) : (fun u ↦ w n u*|(E n).indicator (fun x ↦ Real.exp (F n x)-Real.exp (G n x)) u|) =
      (E n).indicator (fun u ↦ f n u*|Real.exp (F n u)-Real.exp (G n u)|) := by
    funext u
    by_cases hu : u∈E n <;> simp [w,hu]
  refine ⟨?_,h.2.congr fun n ↦ ?_⟩
  · filter_upwards [h.1,hSq] with n hn hs
    have hwI : Integrable (w n) (μ n) :=
      ((memLp_two_iff_integrable_sq (hw n).aestronglyMeasurable).mpr hs.1).integrable (by norm_num)
    rw [hEq n] at hn
    exact ⟨(integrable_indicator_iff (hE n)).mp hwI,(integrable_indicator_iff (hE n)).mp hn⟩
  · rw [hEq n,integral_indicator (hE n)]

theorem exists_integrableOn_and_tendsto_crossoverSourcePositive_shiftedSource_sub_zero
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hWide : Tendsto W atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (k : ℕ) (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤)
    (T : M[k+1]) (hT : T.trace = 0) (a : ℕ → ℂ) (ha : ∀ᶠ n in atTop, ‖a n‖ ≤ 1) :
    let μ (n : ℕ) := ((crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize :
      Measure U[k+1,l n])
    let f (n : ℕ) (u : U[k+1,l n]) := Real.exp (-W n*ginibreFrameExactClosedRemainder (q n) u)
    let F (n : ℕ) (u : U[k+1,l n]) := crossoverSourcePositiveShiftedExponent (W n) (a n) T u
    let G (n : ℕ) (u : U[k+1,l n]) := -crossoverSourcePositiveContinuumCost T (crossoverClosedTangentStatePath (k+1) (l n) u)
    ∃ η₀ > 0, ∀ η > 0, η ≤ η₀ →
      (∀ᶠ n in atTop, IntegrableOn (f n) (ginibreFrameClippingBox η) (μ n) ∧
        IntegrableOn (fun u ↦ f n u*|Real.exp (F n u)-Real.exp (G n u)|) (ginibreFrameClippingBox η) (μ n)) ∧
      Tendsto (fun n ↦ ∫ u in ginibreFrameClippingBox η, f n u*|Real.exp (F n u)-Real.exp (G n u)| ∂μ n) atTop (𝓝 0) := by
  obtain ⟨η₀,hη₀,h⟩ := exists_integrableOn_and_tendsto_crossoverSourcePositive_shiftedSource_sub_zero_all_sources
    q hq₀ hδ hδ' hq hBulk hQL l hL W hW hWide hτ hRatio k hFin a ha
  exact ⟨η₀,hη₀,fun η hη hCut ↦ h η hη hCut T hT⟩

theorem exists_tendsto_integral_crossoverSourcePositive_shiftedSource_sub_zero
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hWide : Tendsto W atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (k : ℕ) (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤)
    (T : M[k+1]) (hT : T.trace = 0) (a : ℕ → ℂ) (ha : ∀ᶠ n in atTop, ‖a n‖ ≤ 1) :
    let μ (n : ℕ) := ((crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize :
      Measure U[k+1,l n])
    let f (n : ℕ) (u : U[k+1,l n]) := Real.exp (-W n*ginibreFrameExactClosedRemainder (q n) u)
    let F (n : ℕ) (u : U[k+1,l n]) := crossoverSourcePositiveShiftedExponent (W n) (a n) T u
    let G (n : ℕ) (u : U[k+1,l n]) := -crossoverSourcePositiveContinuumCost T (crossoverClosedTangentStatePath (k+1) (l n) u)
    ∃ η₀ > 0, ∀ η > 0, η ≤ η₀ →
      Tendsto (fun n ↦ ∫ u in ginibreFrameClippingBox η, f n u*|Real.exp (F n u)-Real.exp (G n u)| ∂μ n) atTop (𝓝 0) := by
  obtain ⟨η₀,hη₀,h⟩ := exists_integrableOn_and_tendsto_crossoverSourcePositive_shiftedSource_sub_zero
    q hq₀ hδ hδ' hq hBulk hQL l hL W hW hWide hτ hRatio k hFin T hT a ha
  exact ⟨η₀,hη₀,fun η hη hCut ↦ (h η hη hCut).2⟩

end NHBandPoisson
