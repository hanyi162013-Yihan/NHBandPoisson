module

public import NHBandPoisson.PinnedRingGibbsBoundedWidthEventBound
public import NHBandPoisson.TightnessFromUniformEventBounds

/-! The nonlinear Gibbs ring profiles are tight when length is at most
a constant times width and the log-prefactor slopes have bounded cost. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem exists_eventually_integral_and_measureReal_pinnedRingGibbsProbabilityLaw_comp_of_boundedWidth
    (q : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hBulk : ∀ᶠ n in atTop, q n ≤ 1 - δ)
    (k : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n + 1)
    (W L : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hL : ∀ n, 0 ≤ L n) (hWidth : Tendsto W atTop atTop)
    (H : ∀ n, RingIncrements (k n + 1) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n y z, H n y - H n z ≤ L n * ∑ i, |y.val i - z.val i|)
    (hFin : ∀ n, (∫⁻ y, gibbsWeight (q n) (W n) (H n) y ∂pinnedIncrementMeasure (k n)) ≠ ∞)
    {A B : ℝ} (hB : 0 ≤ B)
    (hScale : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) / W n ≤ A)
    (hSlope : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) * L n ^ 2 / W n ≤ B) :
    ∃ C > (0 : ℝ), ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        let P := (pinnedRingGibbsProbabilityLaw (k n) (q n) (W n) (H n) (hFin n) :
          Measure (RingIncrements (k n + 1)))
        let Q := (quadraticRingGaussianIncrementLaw (q n) (W n) (k n) : Measure (RingIncrements (k n + 1)))
        (∀ ψ : RingIncrements (k n + 1) → ℝ, Measurable ψ → ∀ B : ℝ, 0 ≤ B → (∀ x, |ψ x| ≤ B) →
          |∫ x, ψ x ∂P| ≤ 2 * B * d n + C * Real.sqrt (∫ x, ψ x ^ 2 ∂Q) ∧
          |∫ x, ψ x ∂Q| ≤ C * Real.sqrt ((∫ x, ψ x ^ 2 ∂P) + 2 * B ^ 2 * d n)) ∧
        ∀ (U : Set (RingIncrements (k n + 1))), MeasurableSet U →
          P.real U ≤ d n + C * Real.sqrt (Q.real U) ∧ Q.real U ≤ d n + C * Real.sqrt (P.real U) := by
  let ℓ (n : ℕ) := k n + 1
  let u (n : ℕ) := 2 * Real.log (W n)
  let r (n : ℕ) := gibbsIncrementRadius δ (W n) (L n) (u n)
  let T (n : ℕ) := Real.sqrt (W n) * r n
  let e (n : ℕ) := 2 * (ℓ n : ℝ) * Real.exp (-(u n))
  obtain ⟨hu, _, hR, hT, he, hgap⟩ := scoreCubeClippedRates_of_boundedWidth_varyingSlope
    hδ ℓ W L (fun _ ↦ by unfold ℓ; omega) hW hL hWidth hB hScale hSlope
  obtain ⟨C, hC, hEvent⟩ := exists_integral_and_measureReal_pinnedRingGibbsProbabilityLaw_comp_of_clipping hδ hδ'
  let K := Real.exp (16 * C * (A + B))
  have hK : 0 < K := Real.exp_pos _
  let a (n : ℕ) := e n + K * Real.sqrt (e n)
  have ha : Tendsto a atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp he
    rw [Real.sqrt_zero] at h
    change Tendsto (fun n ↦ Real.sqrt (e n)) atTop (𝓝 0) at h
    have h' := he.add (h.const_mul K)
    simp only [zero_add, mul_zero] at h'
    exact h'
  let d (n : ℕ) := a n + K * Real.sqrt (a n)
  have hd : Tendsto d atTop (𝓝 0) := by
    have h := ha.add (((Real.continuous_sqrt.tendsto 0).comp ha).const_mul K)
    simpa only [d, Function.comp_apply, Real.sqrt_zero, zero_add, mul_zero] using h
  refine ⟨K, hK, d, hd, ?_⟩
  have hSmallR : ∀ᶠ n in atTop, 2 * r n ≤ 1 := by
    have h := hR.const_mul (2 : ℝ)
    rw [mul_zero] at h
    exact (h.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ hn ↦ hn.le
  have hSmallT : ∀ᶠ n in atTop, 16 * C * T n ^ 3 / W n ≤ 1 := by
    have h := hT.const_mul (16 * C)
    rw [mul_zero] at h
    filter_upwards [h.eventually (Iio_mem_nhds zero_lt_one)] with n hn
    exact (lt_of_le_of_lt (by rw [mul_div_assoc]) hn).le
  filter_upwards [hBulk, hu, hgap, hSmallR, hSmallT, hScale, hSlope] with n hqB huₙ hgapₙ hRₙ hTₙ hAₙ hBₙ
  have h := hEvent (hq n) hqB (hW n) (hL n) hgapₙ huₙ (k n) (hk n)
    (H n) (hH n) (hLip n) (hFin n) hRₙ hTₙ
  let J := Real.exp (16 * C * ((ℓ n : ℝ) / W n + (ℓ n : ℝ) * L n ^ 2 / W n))
  have hJ : J ≤ K :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add hAₙ hBₙ) (by positivity))
  let P := (pinnedRingGibbsProbabilityLaw (k n) (q n) (W n) (H n) (hFin n) :
      Measure (RingIncrements (k n + 1)))
  let Q := (quadraticRingGaussianIncrementLaw (q n) (W n) (k n) : Measure (RingIncrements (k n + 1)))
  have haₙ : e n + J * Real.sqrt (e n) ≤ a n :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right hJ (Real.sqrt_nonneg _))
  have hDₙ : e n + J * Real.sqrt (e n) ≤ d n :=
    haₙ.trans (le_add_of_nonneg_right (by positivity : 0 ≤ K * Real.sqrt (a n)))
  refine ⟨?_, ?_⟩
  · intro ψ hψ B hB hψB
    obtain ⟨hP, hQ⟩ := h.1 ψ hψ B hB hψB
    exact ⟨hP.trans (add_le_add (mul_le_mul_of_nonneg_left hDₙ (by positivity))
      (mul_le_mul_of_nonneg_right hJ (Real.sqrt_nonneg _))),
      hQ.trans (mul_le_mul hJ (Real.sqrt_le_sqrt
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hDₙ (by positivity)))) (Real.sqrt_nonneg _) hK.le)⟩
  · intro U hU
    have hp := (h.2 hU).1
    have hq := (h.2 hU).2
    change P.real U ≤ e n + J * (Real.sqrt (e n) + Real.sqrt (Q.real U)) at hp
    change Q.real U ≤ J * (Real.sqrt (e n + J * Real.sqrt (e n)) + Real.sqrt (P.real U)) at hq
    constructor
    · rw [mul_add, ← add_assoc] at hp
      exact hp.trans (add_le_add (haₙ.trans (le_add_of_nonneg_right (by positivity : 0 ≤ K * Real.sqrt (a n))))
        (mul_le_mul_of_nonneg_right hJ (Real.sqrt_nonneg _)))
    · rw [mul_add] at hq
      have hErr := mul_le_mul hJ (Real.sqrt_le_sqrt haₙ) (Real.sqrt_nonneg _) hK.le
      have ha₀ : 0 ≤ a n := by unfold a e ℓ; positivity
      exact hq.trans (add_le_add (hErr.trans (le_add_of_nonneg_left ha₀))
        (mul_le_mul_of_nonneg_right hJ (Real.sqrt_nonneg _)))

theorem exists_eventually_measureReal_pinnedRingGibbsProbabilityLaw_comp_of_boundedWidth
    (q : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hBulk : ∀ᶠ n in atTop, q n ≤ 1 - δ)
    (k : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n + 1)
    (W L : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hL : ∀ n, 0 ≤ L n) (hWidth : Tendsto W atTop atTop)
    (H : ∀ n, RingIncrements (k n + 1) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n y z, H n y - H n z ≤ L n * ∑ i, |y.val i - z.val i|)
    (hFin : ∀ n, (∫⁻ y, gibbsWeight (q n) (W n) (H n) y ∂pinnedIncrementMeasure (k n)) ≠ ∞)
    {A B : ℝ} (hB : 0 ≤ B)
    (hScale : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) / W n ≤ A)
    (hSlope : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) * L n ^ 2 / W n ≤ B) :
    ∃ C > (0 : ℝ), ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ (U : Set (RingIncrements (k n + 1))), MeasurableSet U →
        let P := (pinnedRingGibbsProbabilityLaw (k n) (q n) (W n) (H n) (hFin n) :
      Measure (RingIncrements (k n + 1)))
        let Q := (quadraticRingGaussianIncrementLaw (q n) (W n) (k n) : Measure (RingIncrements (k n + 1)))
        P.real U ≤ d n + C * Real.sqrt (Q.real U) ∧ Q.real U ≤ d n + C * Real.sqrt (P.real U) := by
  obtain ⟨C, hC, d, hd, h⟩ := exists_eventually_integral_and_measureReal_pinnedRingGibbsProbabilityLaw_comp_of_boundedWidth
    q hq hδ hδ' hBulk k hk W L hW hL hWidth H hH hLip hFin hB hScale hSlope
  exact ⟨C, hC, d, hd, h.mono fun _ hn ↦ hn.2⟩

theorem exists_eventually_measureReal_pinnedRingGibbsProbabilityLaw_le_of_boundedWidth
    (q : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hBulk : ∀ᶠ n in atTop, q n ≤ 1 - δ)
    (k : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n + 1)
    (W L : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hL : ∀ n, 0 ≤ L n) (hWidth : Tendsto W atTop atTop)
    (H : ∀ n, RingIncrements (k n + 1) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n y z, H n y - H n z ≤ L n * ∑ i, |y.val i - z.val i|)
    (hFin : ∀ n, (∫⁻ y, gibbsWeight (q n) (W n) (H n) y ∂pinnedIncrementMeasure (k n)) ≠ ∞)
    {A B : ℝ} (hB : 0 ≤ B)
    (hScale : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) / W n ≤ A)
    (hSlope : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) * L n ^ 2 / W n ≤ B) :
    ∃ C > (0 : ℝ), ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ (U : Set (RingIncrements (k n + 1))), MeasurableSet U →
        (pinnedRingGibbsProbabilityLaw (k n) (q n) (W n) (H n) (hFin n) : Measure _).real U ≤
          d n + C * Real.sqrt ((quadraticRingGaussianIncrementLaw (q n) (W n) (k n) : Measure _).real U) := by
  obtain ⟨C, hC, d, hd, h⟩ := exists_eventually_measureReal_pinnedRingGibbsProbabilityLaw_comp_of_boundedWidth
    q hq hδ hδ' hBulk k hk W L hW hL hWidth H hH hLip hFin hB hScale hSlope
  exact ⟨C, hC, d, hd, h.mono fun _ hn U hU ↦ (hn U hU).1⟩

theorem isTightMeasureSet_quadraticRingInterpolatedPathLaw_varyingEnergy
    (q : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hBulk : ∀ n, q n ≤ 1 - δ)
    (ℓ : ℕ → ℕ) (hℓ : ∀ n, 0 < ℓ n) (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) :
    IsTightMeasureSet (range fun n ↦ (quadraticRingInterpolatedPathLaw (q n) (W n) (ℓ n) :
      Measure C(unitInterval, ℝ))) := by
  let P (n : ℕ) := quadraticRingInterpolatedPathLaw (q n) (W n) (ℓ n)
  apply isTightMeasureSet_range_of_fourth_bound P (B := 3 / (2 * δ / 9) ^ 2) (by positivity)
  · intro n
    let T := quadraticRingInterpolatedPath (ℓ n) (Real.sqrt (W n / (ℓ n : ℝ)))
    change ∀ᵐ f ∂(quadraticRingReferenceGaussian (q n) (W n) (ℓ n)).map T, f 0 = 0
    have hEval : Measurable (fun f : C(unitInterval, ℝ) ↦ f 0) :=
      (continuous_eval_const (0 : unitInterval)).measurable
    apply (ae_map_iff T.continuous.measurable.aemeasurable (measurableSet_eq_fun hEval measurable_const)).mpr
    exact ae_of_all _ fun x ↦ quadraticRingInterpolatedPath_zero _ x
  · exact fun n ↦ fourth_increment_quadraticRingInterpolatedPathLaw (hq n) hδ hδ' (hBulk n) (hW n) (hℓ n)

theorem exists_eventually_measureReal_pinnedRingGibbsInterpolatedPathLaw_comp_of_boundedWidth
    (q : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hBulk : ∀ᶠ n in atTop, q n ≤ 1 - δ)
    (k : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n + 1)
    (W L : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hL : ∀ n, 0 ≤ L n) (hWidth : Tendsto W atTop atTop)
    (H : ∀ n, RingIncrements (k n + 1) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n y z, H n y - H n z ≤ L n * ∑ i, |y.val i - z.val i|)
    (hFin : ∀ n, (∫⁻ y, gibbsWeight (q n) (W n) (H n) y ∂pinnedIncrementMeasure (k n)) ≠ ∞)
    {A B : ℝ} (hB : 0 ≤ B)
    (hScale : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) / W n ≤ A)
    (hSlope : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) * L n ^ 2 / W n ≤ B) :
    ∃ C > (0 : ℝ), ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ (U : Set C(unitInterval, ℝ)), MeasurableSet U →
        let P := (((pinnedRingGibbsProbabilityLaw (k n) (q n) (W n) (H n) (hFin n)).map
          (ringIncrementPathReadout (k n + 1) (Real.sqrt (W n / ((k n + 1 : ℕ) : ℝ))))) :
            Measure C(unitInterval, ℝ))
        let Q := (quadraticRingInterpolatedPathLaw (min (q n) (1 - δ)) (W n) (k n + 1) :
          Measure C(unitInterval, ℝ))
        P.real U ≤ d n + C * Real.sqrt (Q.real U) ∧ Q.real U ≤ d n + C * Real.sqrt (P.real U) := by
  let a (n : ℕ) := min (q n) (1 - δ)
  let T (n : ℕ) := ringIncrementPathReadout (k n + 1) (Real.sqrt (W n / ((k n + 1 : ℕ) : ℝ)))
  let P (n : ℕ) := (pinnedRingGibbsProbabilityLaw (k n) (q n) (W n) (H n) (hFin n)).map (T n)
  let Q (n : ℕ) := quadraticRingInterpolatedPathLaw (a n) (W n) (k n + 1)
  obtain ⟨C, hC, d, hd, hComp⟩ := exists_eventually_measureReal_pinnedRingGibbsProbabilityLaw_comp_of_boundedWidth
    q hq hδ hδ' hBulk k hk W L hW hL hWidth H hH hLip hFin hB hScale hSlope
  refine ⟨C, hC, d, hd, ?_⟩
  change ∀ᶠ n in atTop, ∀ (U : Set C(unitInterval, ℝ)), MeasurableSet U →
    (P n : Measure C(unitInterval, ℝ)).real U ≤ d n + C * Real.sqrt ((Q n : Measure C(unitInterval, ℝ)).real U) ∧
      (Q n : Measure C(unitInterval, ℝ)).real U ≤ d n + C * Real.sqrt ((P n : Measure C(unitInterval, ℝ)).real U)
  filter_upwards [hComp, hBulk] with n hn hnB
  intro U hU
  have hTm : Measurable (T n) := (continuous_ringIncrementPathReadout _ _).measurable
  have hP : (P n : Measure _).real U =
      (pinnedRingGibbsProbabilityLaw (k n) (q n) (W n) (H n) (hFin n) : Measure _).real ((T n) ⁻¹' U) := by
    unfold P
    rw [measureReal_def, ProbabilityMeasure.toMeasure_map, Measure.map_apply hTm hU]
    rfl
  have hQeq : (Q n : Measure _).real U =
      (quadraticRingGaussianIncrementLaw (q n) (W n) (k n) : Measure _).real ((T n) ⁻¹' U) := by
    unfold Q a
    rw [min_eq_left hnB, ← quadraticRingGaussianIncrementLaw_map_path, measureReal_def,
      ProbabilityMeasure.toMeasure_map, Measure.map_apply hTm hU]
    rfl
  rw [hP, hQeq]
  exact hn _ (hTm hU)

theorem exists_eventually_measureReal_pinnedRingGibbsInterpolatedPathLaw_le_of_boundedWidth
    (q : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hBulk : ∀ᶠ n in atTop, q n ≤ 1 - δ)
    (k : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n + 1)
    (W L : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hL : ∀ n, 0 ≤ L n) (hWidth : Tendsto W atTop atTop)
    (H : ∀ n, RingIncrements (k n + 1) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n y z, H n y - H n z ≤ L n * ∑ i, |y.val i - z.val i|)
    (hFin : ∀ n, (∫⁻ y, gibbsWeight (q n) (W n) (H n) y ∂pinnedIncrementMeasure (k n)) ≠ ∞)
    {A B : ℝ} (hB : 0 ≤ B)
    (hScale : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) / W n ≤ A)
    (hSlope : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) * L n ^ 2 / W n ≤ B) :
    ∃ C > (0 : ℝ), ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ (U : Set C(unitInterval, ℝ)), MeasurableSet U →
        ((pinnedRingGibbsProbabilityLaw (k n) (q n) (W n) (H n) (hFin n)).map
          (ringIncrementPathReadout (k n + 1) (Real.sqrt (W n / ((k n + 1 : ℕ) : ℝ)))) :
            Measure C(unitInterval, ℝ)).real U ≤
          d n + C * Real.sqrt ((quadraticRingInterpolatedPathLaw (min (q n) (1 - δ))
            (W n) (k n + 1) : Measure C(unitInterval, ℝ)).real U) := by
  obtain ⟨C, hC, d, hd, h⟩ := exists_eventually_measureReal_pinnedRingGibbsInterpolatedPathLaw_comp_of_boundedWidth
    q hq hδ hδ' hBulk k hk W L hW hL hWidth H hH hLip hFin hB hScale hSlope
  exact ⟨C, hC, d, hd, h.mono fun _ hn U hU ↦ (hn U hU).1⟩

theorem isTightMeasureSet_pinnedRingGibbsInterpolatedPathLaw_of_boundedWidth
    (q : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hBulk : ∀ᶠ n in atTop, q n ≤ 1 - δ)
    (k : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n + 1)
    (W L : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hL : ∀ n, 0 ≤ L n) (hWidth : Tendsto W atTop atTop)
    (H : ∀ n, RingIncrements (k n + 1) → ℝ) (hH : ∀ n, Measurable (H n))
    (hLip : ∀ n y z, H n y - H n z ≤ L n * ∑ i, |y.val i - z.val i|)
    (hFin : ∀ n, (∫⁻ y, gibbsWeight (q n) (W n) (H n) y ∂pinnedIncrementMeasure (k n)) ≠ ∞)
    {A B : ℝ} (hB : 0 ≤ B)
    (hScale : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) / W n ≤ A)
    (hSlope : ∀ᶠ n in atTop, ((k n + 1 : ℕ) : ℝ) * L n ^ 2 / W n ≤ B) :
    IsTightMeasureSet (range fun n ↦ ((pinnedRingGibbsProbabilityLaw (k n) (q n) (W n) (H n) (hFin n)).map
      (ringIncrementPathReadout (k n + 1) (Real.sqrt (W n / ((k n + 1 : ℕ) : ℝ)))) :
        Measure C(unitInterval, ℝ))) := by
  let a (n : ℕ) := min (q n) (1 - δ)
  let T (n : ℕ) := ringIncrementPathReadout (k n + 1) (Real.sqrt (W n / ((k n + 1 : ℕ) : ℝ)))
  let P (n : ℕ) := (pinnedRingGibbsProbabilityLaw (k n) (q n) (W n) (H n) (hFin n)).map (T n)
  let Q (n : ℕ) := quadraticRingInterpolatedPathLaw (a n) (W n) (k n + 1)
  have hQ : IsTightMeasureSet (range fun n ↦ (Q n : Measure C(unitInterval, ℝ))) :=
    isTightMeasureSet_quadraticRingInterpolatedPathLaw_varyingEnergy
      a (fun n ↦ le_min (hq n) (sub_nonneg.mpr hδ')) hδ hδ' (fun _ ↦ min_le_right _ _)
      (fun n ↦ k n + 1) (fun _ ↦ Nat.zero_lt_succ _) W hW
  obtain ⟨C, hC, d, hd, hComp⟩ := exists_eventually_measureReal_pinnedRingGibbsInterpolatedPathLaw_le_of_boundedWidth
    q hq hδ hδ' hBulk k hk W L hW hL hWidth H hH hLip hFin hB hScale hSlope
  exact isTightMeasureSet_range_of_eventually_measureReal_le_sqrt P Q hQ hC d hd hComp

end NHBandPoisson
