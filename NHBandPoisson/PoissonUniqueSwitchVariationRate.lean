module

public import NHBandPoisson.PoissonShortSwitchCountTail
public import NHBandPoisson.PoissonUniqueSwitchFractionMark

/-! A geometric tail for short-window counts bounds the mass
contributed by samples with several switches. This gives a linear
total variation error for the conditional one-switch law. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology BigOperators

namespace NHBandPoisson

theorem lintegral_nat_sub_one_eq_tsum {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {C : Ω → ℕ} (hC : Measurable C) :
    (∫⁻ p, ((C p-1:ℕ):ℝ≥0∞) ∂μ) = ∑' k : ℕ, μ {p | k+2 ≤ C p} := by
  let A (k : ℕ) := {p | k+2 ≤ C p}
  let F (k : ℕ) := (A k).indicator (fun _ : Ω ↦ (1:ℝ≥0∞))
  have hA k : MeasurableSet (A k) := measurableSet_le measurable_const hC
  have hF k : Measurable (F k) := measurable_const.indicator (hA k)
  have hPoint (p : Ω) : ((C p-1:ℕ):ℝ≥0∞) = ∑' k, F k p := by
    rw [tsum_eq_sum (s := Finset.range (C p-1)) (fun k hk ↦ ?_)]
    · have hEq : ∑ k ∈ Finset.range (C p-1), F k p =
          ∑ _ ∈ Finset.range (C p-1), (1:ℝ≥0∞) := by
        apply Finset.sum_congr rfl
        intro k hk
        have h : p ∈ A k := by
          change k+2 ≤ C p
          have := Finset.mem_range.mp hk
          omega
        exact indicator_of_mem h _
      rw [hEq,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    · have h : p ∉ A k := by
        change ¬k+2 ≤ C p
        have := not_lt.mp (fun h ↦ hk (Finset.mem_range.mpr h))
        omega
      exact indicator_of_notMem h _
  simp_rw [hPoint]
  rw [lintegral_tsum (fun k ↦ (hF k).aemeasurable)]
  congr 1
  funext k
  exact lintegral_indicator_one (hA k)

namespace PlanarPoissonSample

set_option synthInstance.maxSize 1024

theorem lintegral_segmentNearestSwitchInteger {r : ℝ} (hr : 0 < r) :
    (∫⁻ p, (segmentNearestSwitchInteger 0 (r:ℂ) p : ℝ≥0∞) ∂law) = ENNReal.ofReal (r*(4/Real.pi)) := by
  have hEval := congrArg (fun μ : Measure SegmentSwitchMark ↦ μ univ) (law_bind_poissonFractionMarkWindow hr)
  rw [Measure.bind_apply MeasurableSet.univ (measurable_poissonFractionMarkWindow r).aemeasurable,
    Measure.smul_apply,smul_eq_mul,measure_univ,mul_one] at hEval
  rw [← hEval]
  apply lintegral_congr_ae
  filter_upwards [ae_poissonFractionMarkWindow_mass_eq r,ae_poissonLineSwitchCount_eq_segmentNearestSwitchInteger hr]
    with p hM hC
  exact (hM.trans hC).symm

theorem lintegral_segmentNearestSwitchInteger_sub_one_le {r : ℝ} (hr : 0 < r) (hR : 4*Real.pi*r ≤ 1/2) :
    (∫⁻ p, ((segmentNearestSwitchInteger 0 (r:ℂ) p-1:ℕ):ℝ≥0∞) ∂law) ≤
      ENNReal.ofReal (2*Real.exp 2*(4*Real.pi*r)^2) := by
  let q := 4*Real.pi*r
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq₁ : q < 1 := hR.trans_lt (by norm_num)
  have hr₁ : r ≤ 1 := by
    have hPi : 1 ≤ 4*Real.pi := by linarith [Real.pi_gt_three]
    have hLe : r ≤ 4*Real.pi*r := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hPi hr.le
    linarith
  have hTail k := law_segmentNearestSwitchInteger_ge_le_short hr hr₁ (k+2)
  rw [lintegral_nat_sub_one_eq_tsum law (measurable_segmentNearestSwitchInteger _ _)]
  refine (ENNReal.tsum_le_tsum hTail).trans ?_
  have hSep (k : ℕ) : Real.exp 2*q^(k+2) = (Real.exp 2*q^2)*q^k := by rw [pow_add]; ring
  change (∑' k : ℕ, ENNReal.ofReal (Real.exp 2*q^(k+2))) ≤ ENNReal.ofReal (2*Real.exp 2*q^2)
  rw [show (fun k : ℕ ↦ ENNReal.ofReal (Real.exp 2*q^(k+2))) =
    (fun k : ℕ ↦ ENNReal.ofReal ((Real.exp 2*q^2)*q^k)) from
    funext fun k ↦ congrArg ENNReal.ofReal (hSep k)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      ((summable_geometric_of_lt_one hq hq₁).mul_left _),tsum_mul_left,tsum_geometric_of_lt_one hq hq₁]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (Real.exp 2*q^2)*2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hHalf : q ≤ 1/2 := hR
      rw [← one_div]
      exact (div_le_iff₀ (by linarith : 0 < 1-q)).mpr (by linarith : 1 ≤ 2*(1-q))
    _ = _ := by ring

theorem shortSwitchCount_mean_sub_oneEvent_le {r : ℝ} (hr : 0 < r) (hR : 4*Real.pi*r ≤ 1/2) :
    r*(4/Real.pi)-law.real (poissonUniqueSwitchEvent r) ≤ 4*Real.exp 2*(4*Real.pi*r)^2 := by
  let C := segmentNearestSwitchInteger 0 (r:ℂ)
  let A : Set State := {p | C p = 1}
  have hC : Measurable C := measurable_segmentNearestSwitchInteger _ _
  have hA : MeasurableSet A := measurableSet_eq_fun hC measurable_const
  let f (p : State) : ℝ≥0∞ := ((C p-1:ℕ):ℝ≥0∞)
  have hf : Measurable f := (Measurable.of_discrete (f := fun k : ℕ ↦ ((k-1:ℕ):ℝ≥0∞))).comp hC
  have hPt (p : State) : (C p : ℝ≥0∞) ≤ A.indicator (fun _ ↦ 1) p + 2*f p := by
    by_cases hp : p ∈ A
    · have he : C p = 1 := hp
      rw [indicator_of_mem hp]
      simp [f,he]
    · rw [indicator_of_notMem hp,zero_add]
      have hNe : C p ≠ 1 := hp
      have hNat : C p ≤ 2*(C p-1) := by omega
      change (C p:ℝ≥0∞) ≤ 2*((C p-1:ℕ):ℝ≥0∞)
      exact_mod_cast hNat
  have hLin : (∫⁻ p, (C p : ℝ≥0∞) ∂law) ≤ law A + 2*∫⁻ p, f p ∂law := by
    refine (lintegral_mono hPt).trans_eq ?_
    rw [lintegral_add_left (measurable_const.indicator hA),
      lintegral_const_mul _ hf]
    exact congrArg (fun a ↦ a + 2*∫⁻ p, f p ∂law) (lintegral_indicator_one hA)
  have hBound := add_le_add_right
    (mul_le_mul_of_nonneg_left (lintegral_segmentNearestSwitchInteger_sub_one_le hr hR)
      (show 0 ≤ (2:ℝ≥0∞) from zero_le)) (law A)
  have he : (∫⁻ p, (C p : ℝ≥0∞) ∂law) = _ := lintegral_segmentNearestSwitchInteger hr
  have h := hLin.trans hBound
  rw [he] at h
  have hFin : law A + 2*ENNReal.ofReal (2*Real.exp 2*(4*Real.pi*r)^2) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top law _,ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top⟩
  have hReal := ENNReal.toReal_mono hFin h
  rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_add (measure_ne_top law _)
    (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),← measureReal_def,← real_poissonUniqueSwitchEvent_eq hr] at hReal
  norm_num at hReal
  linarith

theorem abs_real_conditionalUniqueSwitchFractionMarkLaw_sub_le_linear
    {r : ℝ} (hr : 0 < r) (hR : 4*Real.pi*r ≤ 1/2)
    (h : law (poissonUniqueSwitchEvent r) ≠ 0) {B : Set SegmentSwitchMark} (hB : MeasurableSet B) :
    |(conditionalUniqueSwitchFractionMarkLaw r).real B -
      (uniformSwitchFractionMarkProbability : Measure SegmentSwitchMark).real B| ≤
    16*Real.exp 2*Real.pi^3*r := by
  refine (abs_real_conditionalUniqueSwitchFractionMarkLaw_sub_le hr h hB).trans ?_
  have hPos : 0 < r*(4/Real.pi) := by positivity
  rw [div_div,← div_self hPos.ne',← sub_div]
  apply (div_le_iff₀ hPos).mpr
  refine (shortSwitchCount_mean_sub_oneEvent_le hr hR).trans_eq ?_
  field_simp [Real.pi_ne_zero]
  ring

end PlanarPoissonSample

end NHBandPoisson
