module

public import NHBandPoisson.SphericalCoordinatePoissonLimit
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-! Bounded multiplicative tests for the joint weak law of a real variable
and a locally finite observation. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Topology

namespace NHBandPoisson

open LocallyFiniteBorelObservation

def realExtremeTest (p : ℝ × ExtremeCoordinateProcess) (f : ℕ × CompactLaplaceTest ℝ) :
    Icc (0 : ℝ) 1 :=
  ⟨Real.sigmoid p.1 ^ f.1 * extremeLaplaceEvaluation f.2 p.2,
    mul_nonneg (pow_nonneg (Real.sigmoid_pos _).le _) (extremeLaplaceEvaluation_mem_unitInterval _ _).1,
    (mul_le_of_le_one_left (extremeLaplaceEvaluation_mem_unitInterval _ _).1
      (pow_le_one₀ (Real.sigmoid_pos _).le (Real.sigmoid_lt_one _).le)).trans
      (extremeLaplaceEvaluation_mem_unitInterval _ _).2⟩

theorem continuous_realExtremeTest : Continuous realExtremeTest := by
  apply continuous_pi
  intro f
  exact (((continuous_sigmoid.comp continuous_fst).pow f.1).mul
    ((continuous_extremeLaplaceEvaluation f.2).comp continuous_snd)).subtype_mk _

theorem isEmbedding_realExtremeTest : IsEmbedding realExtremeTest := by
  let axes (u : ℕ × CompactLaplaceTest ℝ → Icc (0 : ℝ) 1) :=
    (u (1, 0), fun f : CompactLaplaceTest ℝ ↦ u (0, f))
  have hAxes : Continuous axes :=
    (continuous_apply _).prodMk (continuous_pi fun _ ↦ continuous_apply _)
  have hLap : IsEmbedding (laplace (X := ℝ)) := ⟨isInducing_laplace, injective_laplace⟩
  have hEq : axes ∘ realExtremeTest = Prod.map unitInterval.sigmoid (laplace (X := ℝ)) := by
    funext p
    apply Prod.ext
    · apply Subtype.ext
      change Real.sigmoid p.1 ^ 1 * (laplace p.2 0 : ℝ) = Real.sigmoid p.1
      rw [pow_one, laplace_zero, mul_one]
    · funext f
      apply Subtype.ext
      change Real.sigmoid p.1 ^ 0 * (laplace p.2 f : ℝ) = _
      rw [pow_zero, one_mul]
      rfl
  have h : IsEmbedding (axes ∘ realExtremeTest) :=
    hEq ▸ Topology.isEmbedding_sigmoid.prodMap hLap
  exact ⟨IsInducing.of_comp continuous_realExtremeTest hAxes h.isInducing,
    fun p q hpq ↦ h.injective (congrArg axes hpq)⟩

theorem tendsto_of_realExtremeTest
    {Q : ProbabilityMeasure (ℝ × ExtremeCoordinateProcess)}
    {P : ℕ → ProbabilityMeasure (ℝ × ExtremeCoordinateProcess)}
    (hQ : (Q : Measure (ℝ × ExtremeCoordinateProcess)).InnerRegularWRT IsCompact IsOpen)
    (h : ∀ f : ℕ × CompactLaplaceTest ℝ, Tendsto (fun n ↦ ∫ p, (realExtremeTest p f : ℝ) ∂P n)
      atTop (𝓝 (∫ p, (realExtremeTest p f : ℝ) ∂Q))) :
    Tendsto P atTop (𝓝 Q) := by
  refine tendsto_of_laplaceCoordinates realExtremeTest isEmbedding_realExtremeTest ?_ ?_ hQ h
  · intro p
    change Real.sigmoid p.1 ^ 0 * (laplace p.2 0 : ℝ) = 1
    rw [pow_zero, laplace_zero, one_mul]
  · intro p f g
    change Real.sigmoid p.1 ^ (f.1 + g.1) * (laplace p.2 (f.2 + g.2) : ℝ) =
      (Real.sigmoid p.1 ^ f.1 * (laplace p.2 f.2 : ℝ)) *
        (Real.sigmoid p.1 ^ g.1 * (laplace p.2 g.2 : ℝ))
    rw [pow_add, laplace_add]
    ring

theorem lipschitzWith_realSigmoid : LipschitzWith 1 Real.sigmoid := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun x ↦ (Real.hasDerivAt_sigmoid x).differentiableAt)
  intro x
  rw [Real.deriv_sigmoid, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.sigmoid_pos x).le (sub_nonneg.mpr (Real.sigmoid_lt_one x).le))]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr (Real.sigmoid_lt_one x).le)
    (Real.sigmoid_lt_one x).le).trans (sub_le_self _ (Real.sigmoid_pos x).le)

theorem abs_realExtremeTest_sub_le (p q : ℝ × ExtremeCoordinateProcess) (f : ℕ × CompactLaplaceTest ℝ) :
    |(realExtremeTest p f : ℝ) - realExtremeTest q f| ≤
      (f.1 : ℝ) * dist p.1 q.1 + |extremeLaplaceEvaluation f.2 p.2 - extremeLaplaceEvaluation f.2 q.2| := by
  let a := Real.sigmoid p.1 ^ f.1
  let b := Real.sigmoid q.1 ^ f.1
  let c := extremeLaplaceEvaluation f.2 p.2
  let d := extremeLaplaceEvaluation f.2 q.2
  have hb : b ∈ Icc (0 : ℝ) 1 :=
    ⟨pow_nonneg (Real.sigmoid_pos _).le _, pow_le_one₀ (Real.sigmoid_pos _).le (Real.sigmoid_lt_one _).le⟩
  have hc : c ∈ Icc (0 : ℝ) 1 := extremeLaplaceEvaluation_mem_unitInterval _ _
  have hSig : |Real.sigmoid p.1 - Real.sigmoid q.1| ≤ dist p.1 q.1 := by
    simpa only [Real.dist_eq (Real.sigmoid _) (Real.sigmoid _), NNReal.coe_one, one_mul] using
      lipschitzWith_realSigmoid.dist_le_mul p.1 q.1
  have hPow : |a - b| ≤ (f.1 : ℝ) * dist p.1 q.1 := by
    refine (abs_pow_sub_pow_le (Real.sigmoid p.1) (Real.sigmoid q.1) f.1).trans ?_
    rw [abs_of_nonneg (Real.sigmoid_pos p.1).le, abs_of_nonneg (Real.sigmoid_pos q.1).le]
    have hMax : max (Real.sigmoid p.1) (Real.sigmoid q.1) ^ (f.1 - 1) ≤ 1 :=
      pow_le_one₀ (le_max_of_le_left (Real.sigmoid_pos _).le)
        (max_le (Real.sigmoid_lt_one _).le (Real.sigmoid_lt_one _).le)
    exact (mul_le_of_le_one_right (by positivity) hMax).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hSig (Nat.cast_nonneg _))
  change |a * c - b * d| ≤ _
  refine (abs_sub_le (a * c) (b * c) (b * d)).trans ?_
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hc.1, abs_of_nonneg hb.1]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hc.2).trans hPow)
    (mul_le_of_le_one_left (abs_nonneg _) hb.2)

theorem tendsto_realExtremeObservationLaw_of_close {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {F G : ∀ n, Ω n → ℝ × ExtremeCoordinateProcess}
    (hF : ∀ n, Measurable (F n)) (hG : ∀ n, Measurable (G n))
    {Q : ProbabilityMeasure (ℝ × ExtremeCoordinateProcess)}
    (hQ : (Q : Measure (ℝ × ExtremeCoordinateProcess)).InnerRegularWRT IsCompact IsOpen)
    (hWeak : Tendsto (fun n ↦ observationLaw (μ n) (hF n)) atTop (𝓝 Q))
    (hReal : ∀ ε > 0, Tendsto (fun n ↦ (μ n).real {x | ε < dist (F n x).1 (G n x).1}) atTop (𝓝 0))
    (hPoints : ∀ f : CompactLaplaceTest ℝ, ∀ ε > 0,
      Tendsto (fun n ↦ (μ n).real {x | ε <
        |extremeLaplaceEvaluation f (F n x).2 - extremeLaplaceEvaluation f (G n x).2|}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ observationLaw (μ n) (hG n)) atTop (𝓝 Q) := by
  apply tendsto_of_realExtremeTest hQ
  intro f
  let T (p : ℝ × ExtremeCoordinateProcess) := (realExtremeTest p f : ℝ)
  have hT : Continuous T := continuous_subtype_val.comp ((continuous_apply f).comp continuous_realExtremeTest)
  let fB := BoundedContinuousFunction.ofNormedAddCommGroup T hT 1 (fun p ↦ by
    rw [Real.norm_of_nonneg (realExtremeTest p f).property.1]
    exact (realExtremeTest p f).property.2)
  have hExpect := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak) fB
  have hDif : Tendsto (fun n ↦ dist
      (∫ p, T p ∂observationLaw (μ n) (hF n)) (∫ p, T p ∂observationLaw (μ n) (hG n))) atTop (𝓝 0) := by
    change Tendsto (fun n ↦ dist
      (∫ p, T p ∂(μ n).map (F n)) (∫ p, T p ∂(μ n).map (G n))) atTop (𝓝 0)
    simp_rw [integral_map (hF _).aemeasurable hT.aestronglyMeasurable,
      integral_map (hG _).aemeasurable hT.aestronglyMeasurable]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let d := ε / 2
    let e := d / (2 * ((f.1 : ℝ) + 1))
    have hd : 0 < d := half_pos hε
    have he : 0 < e := div_pos hd (by positivity)
    filter_upwards [(hReal e he).eventually (gt_mem_nhds (half_pos hd)),
      (hPoints f.2 (d / 2) (half_pos hd)).eventually (gt_mem_nhds (half_pos hd))] with n hn₁ hn₂
    have hSub : {x | d < |T (F n x) - T (G n x)|} ⊆
        {x | e < dist (F n x).1 (G n x).1} ∪
          {x | d / 2 < |extremeLaplaceEvaluation f.2 (F n x).2 - extremeLaplaceEvaluation f.2 (G n x).2|} := by
      intro x hx
      by_contra hOutside
      have hA : dist (F n x).1 (G n x).1 ≤ e := le_of_not_gt (fun hf ↦ hOutside (Or.inl hf))
      have hB : |extremeLaplaceEvaluation f.2 (F n x).2 -
        extremeLaplaceEvaluation f.2 (G n x).2| ≤ d / 2 := le_of_not_gt (fun hf ↦ hOutside (Or.inr hf))
      have he' : (f.1 : ℝ) * e ≤ d / 2 := by
        unfold e
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
      have h := (abs_realExtremeTest_sub_le (F n x) (G n x) f).trans
        (add_le_add ((mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _)).trans he') hB)
      exact (not_lt_of_ge (h.trans_eq (by ring))) hx
    have hSmall := (measureReal_mono (μ := μ n) hSub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    have h := abs_integral_sub_le_of_laplace_values (μ n) (hT.measurable.comp (hF n))
      (hT.measurable.comp (hG n)) (fun x ↦ (realExtremeTest (F n x) f).property)
      (fun x ↦ (realExtremeTest (G n x) f).property) hd.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, Real.dist_eq]
    exact h.trans_lt (by dsimp [d] at hSmall hn₁ hn₂ ⊢; linarith)
  exact hExpect.congr_dist hDif

end NHBandPoisson
