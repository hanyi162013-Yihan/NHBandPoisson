module

public import NHBandPoisson.WeakObservationAlmostSureCoupling
public import Mathlib.MeasureTheory.Function.L2Space

/-! Weak convergence and convergence of second moments give a
mean-square coupling on the real line. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory
open scoped Topology

namespace NHBandPoisson

theorem sq_sub_le_abs_sq_sub_sq_add_min (x y : ℝ) :
    (x - y) ^ 2 ≤ 2 * |x ^ 2 - y ^ 2| + min ((x - y) ^ 2) (4 * y ^ 2) := by
  by_cases h : (x - y) ^ 2 ≤ 4 * y ^ 2
  · rw [min_eq_left h]
    linarith [abs_nonneg (x ^ 2 - y ^ 2)]
  · rw [min_eq_right (le_of_lt (lt_of_not_ge h))]
    nlinarith [sq_nonneg (x + y), le_abs_self (x ^ 2 - y ^ 2)]

set_option maxHeartbeats 1000000 in
theorem tendsto_integral_sq_sub_of_ae_and_second_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hX : ∀ n, MemLp (X n) 2 μ) (hY : MemLp Y 2 μ)
    (hAE : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Y ω)))
    (hMoment : Tendsto (fun n ↦ ∫ ω, (X n ω) ^ 2 ∂μ) atTop (𝓝 (∫ ω, (Y ω) ^ 2 ∂μ))) :
    Tendsto (fun n ↦ ∫ ω, (X n ω - Y ω) ^ 2 ∂μ) atTop (𝓝 0) := by
  let A n (ω : Ω) := (X n ω) ^ 2
  let B (ω : Ω) := (Y ω) ^ 2
  let F n (ω : Ω) := min (A n ω) (B ω)
  let D n (ω : Ω) := (X n ω - Y ω) ^ 2
  let T n (ω : Ω) := min (D n ω) (4 * B ω)
  have hA n : Integrable (A n) μ := (memLp_two_iff_integrable_sq (hX n).aestronglyMeasurable).mp (hX n)
  have hB : Integrable B μ := (memLp_two_iff_integrable_sq hY.aestronglyMeasurable).mp hY
  have hD n : Integrable (D n) μ :=
    (memLp_two_iff_integrable_sq ((hX n).sub hY).aestronglyMeasurable).mp ((hX n).sub hY)
  have hF n : AEStronglyMeasurable (F n) μ :=
    ((hA n).aemeasurable.min hB.aemeasurable).aestronglyMeasurable
  have hFBound n : ∀ᵐ ω ∂μ, ‖F n ω‖ ≤ B ω := ae_of_all _ fun ω ↦ by
    rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
    exact min_le_right _ _
  have hFLimit : Tendsto (fun n ↦ ∫ ω, F n ω ∂μ) atTop (𝓝 (∫ ω, B ω ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence B hF hB hFBound
    filter_upwards [hAE] with ω hω
    simpa only [F, A, B, min_self] using (hω.pow 2).min (tendsto_const_nhds (x := B ω))
  have hFInt n : Integrable (F n) μ := hB.mono' (hF n) (hFBound n)
  have hAbsEq n : (∫ ω, |A n ω - B ω| ∂μ) =
      (∫ ω, A n ω ∂μ) + (∫ ω, B ω ∂μ) - 2 * ∫ ω, F n ω ∂μ := by
    have hEq (ω : Ω) : |A n ω - B ω| = A n ω + B ω - 2 * F n ω := by
      rcases le_total (A n ω) (B ω) with h | h
      · change _ = A n ω + B ω - 2 * min (A n ω) (B ω)
        rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · change _ = A n ω + B ω - 2 * min (A n ω) (B ω)
        rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring
    simp_rw [hEq]
    have hSub := integral_sub ((hA n).add hB) ((hFInt n).const_mul 2)
    simp only [Pi.add_apply] at hSub
    rw [hSub, integral_add (hA n) hB, integral_const_mul]
  have hAbs : Tendsto (fun n ↦ ∫ ω, |A n ω - B ω| ∂μ) atTop (𝓝 0) := by
    simp_rw [hAbsEq]
    have h := (hMoment.add (tendsto_const_nhds (x := ∫ ω, B ω ∂μ))).sub (hFLimit.const_mul 2)
    convert h using 2 <;> ring
  have hT n : AEStronglyMeasurable (T n) μ :=
    ((hD n).aemeasurable.min (hB.aemeasurable.const_mul 4)).aestronglyMeasurable
  have hTBound n : ∀ᵐ ω ∂μ, ‖T n ω‖ ≤ 4 * B ω := ae_of_all _ fun ω ↦ by
    rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (by dsimp [B]; positivity))]
    exact min_le_right _ _
  have hTInt n : Integrable (T n) μ := (hB.const_mul 4).mono' (hT n) (hTBound n)
  have hTLimit : Tendsto (fun n ↦ ∫ ω, T n ω ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero Ω ℝ]
    apply tendsto_integral_of_dominated_convergence (fun ω ↦ 4 * B ω) hT (hB.const_mul 4) hTBound
    filter_upwards [hAE] with ω hω
    have h := ((hω.sub (tendsto_const_nhds (x := Y ω))).pow 2).min (tendsto_const_nhds (x := 4 * B ω))
    simpa only [T, D, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
      min_eq_left (show 0 ≤ 4 * B ω by dsimp [B]; positivity), Pi.zero_apply] using h
  have hBound n : (∫ ω, D n ω ∂μ) ≤
      2 * (∫ ω, |A n ω - B ω| ∂μ) + ∫ ω, T n ω ∂μ := by
    have hI : Integrable (fun ω ↦ 2 * |A n ω - B ω|) μ :=
      ((hA n).sub hB).abs.const_mul 2
    calc
      _ ≤ ∫ ω, 2 * |A n ω - B ω| + T n ω ∂μ :=
        integral_mono (hD n) (hI.add (hTInt n)) (fun ω ↦ sq_sub_le_abs_sq_sub_sq_add_min (X n ω) (Y ω))
      _ = _ := by rw [integral_add hI (hTInt n), integral_const_mul]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun n ↦ integral_nonneg (fun _ ↦ sq_nonneg _)) hBound
  simpa only [mul_zero, zero_add] using (hAbs.const_mul 2).add hTLimit

set_option maxHeartbeats 1300000 in
theorem exists_realLaw_meanSquareCoupling_of_weak
    (P : ℕ → ProbabilityMeasure ℝ) (Q : ProbabilityMeasure ℝ)
    (hWeak : Tendsto P atTop (𝓝 Q))
    (hP : ∀ n, MemLp (id : ℝ → ℝ) 2 (P n : Measure ℝ)) (hQ : MemLp (id : ℝ → ℝ) 2 (Q : Measure ℝ))
    (hMoment : Tendsto (fun n ↦ ∫ x : ℝ, x ^ 2 ∂(P n : Measure ℝ)) atTop
      (𝓝 (∫ x : ℝ, x ^ 2 ∂(Q : Measure ℝ)))) :
    ∃ C : ℕ → ProbabilityMeasure (ℝ × ℝ),
      (∀ n, (C n).map Prod.fst = P n) ∧ (∀ n, (C n).map Prod.snd = Q) ∧
      Tendsto (fun n ↦ ∫ x : ℝ × ℝ, (x.1 - x.2) ^ 2 ∂(C n : Measure (ℝ × ℝ))) atTop (𝓝 0) := by
  have hId (R : ProbabilityMeasure ℝ) : observationLaw (R : Measure ℝ) measurable_id = R :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  obtain ⟨μ, hμQ, hμP, hAE⟩ := exists_fullSequenceObservationCoupling_of_weak
    (fun n ↦ (P n : Measure ℝ)) (Q : Measure ℝ) (fun _ ↦ id) (fun _ ↦ measurable_id) id measurable_id
    (by simpa only [hId] using hWeak)
  let Ω := (ℝ × ℝ) × (ℕ → ℝ)
  let X (n : ℕ) (x : Ω) := x.2 n
  let Y (x : Ω) := x.1.1
  have hX n : Measurable (X n) := (measurable_pi_apply n).comp measurable_snd
  have hY : Measurable Y := measurable_fst.comp measurable_fst
  have hXMP n : MeasurePreserving (X n) μ (P n : Measure ℝ) := ⟨hX n, hμP n⟩
  have hYMP : MeasurePreserving Y μ (Q : Measure ℝ) := ⟨hY, hμQ⟩
  have : IsProbabilityMeasure (μ.map Y) := hμQ.symm ▸ inferInstance
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mp inferInstance
  let C n := observationLaw μ ((hX n).prodMk hY)
  refine ⟨C, ?_, ?_, ?_⟩
  · intro n
    apply ProbabilityMeasure.toMeasure_injective
    change (μ.map (fun x ↦ (X n x, Y x))).map Prod.fst = _
    rw [Measure.map_map measurable_fst ((hX n).prodMk hY),
      show Prod.fst ∘ (fun x ↦ (X n x, Y x)) = X n from rfl, hμP n]
  · intro n
    apply ProbabilityMeasure.toMeasure_injective
    change (μ.map (fun x ↦ (X n x, Y x))).map Prod.snd = _
    rw [Measure.map_map measurable_snd ((hX n).prodMk hY),
      show Prod.snd ∘ (fun x ↦ (X n x, Y x)) = Y from rfl, hμQ]
  · have hMomentMap {R : ProbabilityMeasure ℝ} {F : Ω → ℝ} (hF : MeasurePreserving F μ (R : Measure ℝ)) :
        (∫ x, (F x) ^ 2 ∂μ) = ∫ y : ℝ, y ^ 2 ∂(R : Measure ℝ) := by
      have h := integral_map hF.aemeasurable ((measurable_id.pow_const 2).aestronglyMeasurable)
      rw [hF.map_eq] at h
      exact h.symm
    have hL := tendsto_integral_sq_sub_of_ae_and_second_moments μ (X := X) (Y := Y)
      (fun n ↦ (hP n).comp_measurePreserving (hXMP n)) (hQ.comp_measurePreserving hYMP) hAE
      (by simpa only [id_eq, hMomentMap (hXMP _), hMomentMap hYMP] using hMoment)
    apply hL.congr
    intro n
    have hF : Measurable (fun x : ℝ × ℝ ↦ (x.1 - x.2) ^ 2) :=
      (measurable_fst.sub measurable_snd).pow_const 2
    exact (integral_map ((hX n).prodMk hY).aemeasurable hF.aestronglyMeasurable).symm

end NHBandPoisson
