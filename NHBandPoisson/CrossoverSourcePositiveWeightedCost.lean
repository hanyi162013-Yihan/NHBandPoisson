module

public import NHBandPoisson.CrossoverSourcePositiveActualCost
public import NHBandPoisson.CrossoverSourceWeightedFourthMoment

/-! The leading positive source exponential can be replaced in
weighted mean by the continuum Gram functional on the actual clipping box. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology ENNReal

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "U[" k "," l "]" => (GinibreHermitianComponent k → RingIncrements (l+1))

theorem abs_crossoverSource_exp_neg_sub_le_abs {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x)-Real.exp (-y)| ≤ |x-y| := by
  wlog h : x ≤ y generalizing x y
  · rw [abs_sub_comm (Real.exp (-x)),abs_sub_comm x]
    exact this hy hx (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg h))),abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
  have he : Real.exp (-x)-Real.exp (-y) = Real.exp (-x)*(1-Real.exp (-(y-x))) := by
    rw [mul_sub,mul_one,← Real.exp_add,show -x + -(y-x) = -y by ring]
  rw [he]
  have h₀ : 0 ≤ 1-Real.exp (-(y-x)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr h)))
  exact ((mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)) h₀).trans_eq
    (one_mul _)).trans (by linarith only [Real.add_one_le_exp (-(y-x))])

set_option maxHeartbeats 9100000 in
theorem exists_tendsto_integral_crossoverSourcePositive_weightedCost_sub_zero
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hWide : Tendsto W atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (k : ℕ) (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤)
    (T : M[k+1]) :
    let μ (n : ℕ) := ((crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize :
      Measure U[k+1,l n])
    let f (n : ℕ) (u : U[k+1,l n]) := Real.exp (-W n*ginibreFrameExactClosedRemainder (q n) u)
    let d (n : ℕ) (u : U[k+1,l n]) := Real.exp (-crossoverSourcePositiveFiniteCost (W n) T u) -
      Real.exp (-crossoverSourcePositiveContinuumCost T (crossoverClosedTangentStatePath (k+1) (l n) u))
    ∃ η₀ > 0, ∀ η > 0, η ≤ η₀ →
      Tendsto (fun n ↦ ∫ u in ginibreFrameClippingBox η, f n u * |d n u| ∂μ n) atTop (𝓝 0) := by
  intro μ f d
  let A (n : ℕ) := (crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize
  let : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (A n : Measure U[k+1,l n]))
  let X (n : ℕ) (u : U[k+1,l n]) := crossoverSourcePositiveFiniteCost (W n) T u
  let Y (n : ℕ) (u : U[k+1,l n]) := crossoverSourcePositiveContinuumCost T (crossoverClosedTangentStatePath (k+1) (l n) u)
  have hX (n : ℕ) : Measurable (X n) := measurable_crossoverSourcePositiveFiniteCost _ _
  have hY (n : ℕ) : Measurable (Y n) := (continuous_crossoverSourcePositiveContinuumCost T).measurable.comp
    (measurable_crossoverClosedTangentStatePath _ _)
  have hX₀ (n : ℕ) (u : U[k+1,l n]) : 0 ≤ X n u := crossoverSourcePositiveFiniteCost_nonneg (hW n).le T u
  have hY₀ (n : ℕ) (u : U[k+1,l n]) : 0 ≤ Y n u := crossoverSourcePositiveContinuumCost_nonneg _ _
  let D (n : ℕ) (u : U[k+1,l n]) : ℂ := (d n u:ℂ)
  have hD (n : ℕ) : Measurable (D n) := Complex.continuous_ofReal.measurable.comp
    (((hX n).neg.exp).sub (hY n).neg.exp)
  have hNorm (n : ℕ) (u : U[k+1,l n]) : ‖D n u‖ = |d n u| := by unfold D; rw [Complex.norm_real,Real.norm_eq_abs]
  have hBnd (n : ℕ) (u : U[k+1,l n]) : ‖D n u‖ ≤ 2 := by
    rw [hNorm]
    change |Real.exp (-X n u)-Real.exp (-Y n u)| ≤ 2
    refine (abs_sub _ _).trans ((add_le_add ?_ ?_).trans_eq (by norm_num : (1:ℝ)+1 = 2))
    · rw [abs_of_nonneg (Real.exp_nonneg _)]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hX₀ n u))
    · rw [abs_of_nonneg (Real.exp_nonneg _)]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hY₀ n u))
  have hFour : ∀ᶠ n in atTop, Integrable (fun u ↦ ‖D n u‖^4) (μ n) ∧
      (∫ u, ‖D n u‖^4 ∂μ n) ≤ 16 := .of_forall fun n ↦ by
    have hTerm (u : U[k+1,l n]) : ‖D n u‖^4 ≤ (16:ℝ) :=
      (pow_le_pow_left₀ (norm_nonneg _) (hBnd n u) 4).trans_eq (by norm_num)
    have hI : Integrable (fun u ↦ ‖D n u‖^4) (μ n) := (integrable_const (16:ℝ)).mono'
      ((hD n).norm.pow_const 4).aestronglyMeasurable (.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]; exact hTerm u)
    exact ⟨hI,(integral_mono hI (integrable_const (16:ℝ)) hTerm).trans_eq (by simp)⟩
  have hP : ∀ ε > 0, Tendsto (fun n ↦ (μ n).real {u | ε < ‖D n u‖}) atTop (𝓝 0) := by
    intro ε hε
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ ?_)
      (tendsto_measureReal_crossoverSourcePositive_actualCost_gt q hq₀ hδ hδ' hq hBulk hQL l hL W hW hWide hτ hRatio k hFin T hε)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro u hu
    have h := abs_crossoverSource_exp_neg_sub_le_abs (hX₀ n u) (hY₀ n u)
    exact ((show ε < ‖D n u‖ from hu).trans_eq (hNorm n u)).trans_le h
  have hq₀' : q₀ < 1 := by
    have h := le_of_tendsto hQL (.of_forall hBulk)
    linarith
  obtain ⟨η₀,B,hη₀,hB,hSq₀⟩ := exists_lintegral_crossoverNormalizedQuadraticCutoffLikelihood_le
    q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ hRatio k 2 hFin
  refine ⟨η₀,hη₀,?_⟩
  intro η hη hCut
  let E (n : ℕ) : Set U[k+1,l n] := ginibreFrameClippingBox η
  let w (n : ℕ) := (E n).indicator (f n)
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_ginibreFrameClippingBox η
  have hw (n : ℕ) : Measurable (w n) :=
    (((measurable_ginibreFrameExactClosedRemainder _).const_mul _).exp).indicator (hE n)
  have hw₀ (n : ℕ) (u : U[k+1,l n]) : 0 ≤ w n u := by
    by_cases hu : u ∈ E n <;> simp [w, hu, f,Real.exp_nonneg]
  have hSq : ∀ᶠ n in atTop, Integrable (fun u ↦ (w n u)^2) (μ n) ∧
      (∫ u, (w n u)^2 ∂μ n) ≤ B := by
    filter_upwards [hSq₀ hη hCut] with n hn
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
  have h := tendsto_integral_crossoverSource_weighted_norm_zero_of_fourth μ w hw hw₀ D hD hB.le
    (by norm_num : (0:ℝ) ≤ 16) hSq hFour hP
  refine h.congr fun n ↦ ?_
  rw [← integral_indicator (hE n)]
  apply integral_congr_ae
  filter_upwards with u
  by_cases hu : u ∈ E n <;> simp [w,hNorm,hu]

end NHBandPoisson
