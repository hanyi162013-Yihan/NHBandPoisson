module

public import NHBandPoisson.CrossoverCountMomentDetermination
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Uniform exponential moments control weak subsequences of count laws
and the passage of factorial moments to their limits. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I]
local notation "V" => I → ℕ

private theorem isCompact_crossoverCountVectorSize_sublevel (n : ℕ) :
    IsCompact {x : V | crossoverCountVectorSize x ≤ (n : ℝ)} := by
  apply isCompact_iff_finite.mpr
  let e (x : I → Fin (n + 1)) : V := fun i ↦ (x i).val
  refine (Set.finite_range e).subset ?_
  intro x hx
  have hle (i : I) : x i ≤ n := by
    have hi : (x i : ℝ) ≤ crossoverCountVectorSize x :=
      Finset.single_le_sum (f := fun j ↦ (x j : ℝ)) (fun _ _ ↦ by positivity) (Finset.mem_univ i)
    exact_mod_cast hi.trans hx
  exact ⟨fun i ↦ ⟨x i, Nat.lt_succ_of_le (hle i)⟩, rfl⟩

theorem isTightMeasureSet_crossoverCount_of_exponentialBound
    (S : Set (Measure V)) {a B : ℝ} (ha : 0 < a)
    (hExp : ∀ μ ∈ S, (∫⁻ x, ENNReal.ofReal (Real.exp (a * crossoverCountVectorSize x)) ∂μ) ≤ ENNReal.ofReal B) :
    IsTightMeasureSet S := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε ↦ ?_
  by_cases hεtop : ε = ⊤
  · exact ⟨∅, isCompact_empty, fun μ hμ ↦ hεtop ▸ le_top⟩
  have hεReal : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
  have hLarge : Tendsto (fun n : ℕ ↦ Real.exp (a * (n : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos ha).mpr tendsto_natCast_atTop_atTop)
  obtain ⟨n, hn⟩ := (hLarge.eventually (eventually_ge_atTop (B / ε.toReal))).exists
  let K := {x : V | crossoverCountVectorSize x ≤ (n : ℝ)}
  let f (x : V) := ENNReal.ofReal (Real.exp (a * crossoverCountVectorSize x))
  let q := ENNReal.ofReal (Real.exp (a * (n : ℝ)))
  have hq₀ : q ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hqTop : q ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨K, isCompact_crossoverCountVectorSize_sublevel n, fun μ hμ ↦ ?_⟩
  calc
    μ Kᶜ ≤ μ {x | q ≤ f x} := by
      apply measure_mono
      intro x hx
      have hx' : (n : ℝ) ≤ crossoverCountVectorSize x := le_of_not_ge hx
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx' ha.le))
    _ ≤ (∫⁻ x, f x ∂μ) / q := meas_ge_le_lintegral_div Measurable.of_discrete.aemeasurable hq₀ hqTop
    _ ≤ ENNReal.ofReal B / q := by gcongr; exact hExp μ hμ
    _ ≤ ε := by
      rw [show q = ENNReal.ofReal (Real.exp (a * (n : ℝ))) from rfl,
        ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← ENNReal.ofReal_toReal hεtop]
      apply ENNReal.ofReal_le_ofReal
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      exact ((div_le_iff₀ hεReal).mp hn).trans_eq (mul_comm _ _)

theorem lintegral_crossoverCount_exponentialMoment_le_of_tendsto
    (μ : ℕ → ProbabilityMeasure V) (ν : ProbabilityMeasure V) (hWeak : Tendsto μ atTop (𝓝 ν))
    (a : ℝ) {B : ℝ≥0∞}
    (hExp : ∀ n, (∫⁻ x, ENNReal.ofReal (Real.exp (a * crossoverCountVectorSize x)) ∂(μ n : Measure V)) ≤ B) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (a * crossoverCountVectorSize x)) ∂(ν : Measure V)) ≤ B := by
  have hLower := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (f := fun x : V ↦ Real.exp (a * crossoverCountVectorSize x)) continuous_of_discreteTopology
    (fun x ↦ Real.exp_nonneg _) (fun _ hO ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto hWeak hO)
  exact hLower.trans (Filter.liminf_le_of_frequently_le (Frequently.of_forall hExp))

set_option maxHeartbeats 2700000 in
theorem tendsto_integral_crossoverCountFunction_of_exponentialBound
    (μ : ℕ → ProbabilityMeasure V) (ν : ProbabilityMeasure V) (hWeak : Tendsto μ atTop (𝓝 ν))
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hExp : ∀ n, (∫⁻ x, ENNReal.ofReal (Real.exp (a * crossoverCountVectorSize x)) ∂(μ n : Measure V)) ≤
      ENNReal.ofReal B)
    (f : V → ℝ) {C : ℝ} (hC : 0 ≤ C) (hf₀ : ∀ x, 0 ≤ f x)
    (hf₁ : ∀ x, f x ≤ C * Real.exp (a / 2 * crossoverCountVectorSize x)) :
    Tendsto (fun n ↦ ∫ x, f x ∂(μ n : Measure V)) atTop (𝓝 (∫ x, f x ∂(ν : Measure V))) := by
  let S := crossoverCountVectorSize (I := I)
  let g (x : V) := Real.exp (a * S x)
  have hExpL := lintegral_crossoverCount_exponentialMoment_le_of_tendsto μ ν hWeak a hExp
  have hIntegrate (ρ : Measure V) (hρ : (∫⁻ x, ENNReal.ofReal (g x) ∂ρ) ≤ ENNReal.ofReal B) :
      Integrable g ρ ∧ (∫ x, g x ∂ρ) ≤ B := by
    have hg₀ : ∀ x, 0 ≤ g x := fun x ↦ Real.exp_nonneg _
    have hg : Integrable g ρ := (lintegral_ofReal_ne_top_iff_integrable
      Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ hg₀)).mp
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hρ)
    refine ⟨hg, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ hg₀)] at hρ
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp hρ
  have hMain (ρ : Measure V) (hρ : Integrable g ρ) : Integrable f ρ := by
    apply (hρ.const_mul C).mono' Measurable.of_discrete.aestronglyMeasurable
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_of_nonneg (hf₀ x)]
    exact (hf₁ x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (crossoverCountVectorSize_nonneg x))) hC)
  let f₀ (r : ℝ) (x : V) := if S x ≤ r then f x else 0
  let c (r : ℝ) := C * Real.exp (-(a / 2) * r)
  have hTail (r : ℝ) (x : V) : 0 ≤ f x - f₀ r x ∧ f x - f₀ r x ≤ c r * g x := by
    by_cases hx : S x ≤ r
    · simp only [f₀, hx, ite_true, sub_self, le_refl, true_and]
      exact mul_nonneg (mul_nonneg hC (Real.exp_nonneg _)) (Real.exp_nonneg _)
    · simp only [f₀, hx, ite_false, sub_zero]
      refine ⟨hf₀ x, (hf₁ x).trans ?_⟩
      unfold c g
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC
      have h := mul_le_mul_of_nonneg_left (le_of_not_ge hx) (by linarith : 0 ≤ a / 2)
      linarith only [h]
  have hDiff (r : ℝ) (ρ : Measure V) [IsProbabilityMeasure ρ]
      (hρ : (∫⁻ x, ENNReal.ofReal (g x) ∂ρ) ≤ ENNReal.ofReal B) :
      dist (∫ x, f x ∂ρ) (∫ x, f₀ r x ∂ρ) ≤ c r * B := by
    obtain ⟨hg, hG⟩ := hIntegrate ρ hρ
    have hI : Integrable f ρ := hMain ρ hg
    have hI₀ : Integrable (f₀ r) ρ := by
      apply hI.mono' Measurable.of_discrete.aestronglyMeasurable
      refine ae_of_all _ fun x ↦ ?_
      by_cases hx : S x ≤ r <;> simp [f₀, hx, abs_of_nonneg (hf₀ x), hf₀ x]
    rw [Real.dist_eq, ← integral_sub hI hI₀, abs_of_nonneg (integral_nonneg fun x ↦ (hTail r x).1)]
    refine (integral_mono (hI.sub hI₀) (hg.const_mul (c r)) (fun x ↦ (hTail r x).2)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hG (mul_nonneg hC (Real.exp_nonneg _))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hDecay : Tendsto (fun r : ℝ ↦ c r * B) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (by linarith : -(a / 2) < 0)).mpr
        (tendsto_id : Tendsto (fun x : ℝ ↦ x) atTop atTop))
    simpa only [c, Function.comp_apply, id_eq, mul_zero, zero_mul] using (h.const_mul C).mul_const B
  obtain ⟨r, hr⟩ := (hDecay.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 3 from by positivity))).exists
  have hfBound (x : V) : ‖f₀ r x‖ ≤ C * Real.exp (a / 2 * r) := by
    by_cases hx : S x ≤ r
    · unfold f₀
      rw [ite_eq_left hx, Real.norm_of_nonneg (hf₀ x)]
      exact (hf₁ x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hx (by linarith))) hC)
    · simp only [f₀, hx, ite_false, norm_zero]
      exact mul_nonneg hC (Real.exp_nonneg _)
  let G := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (f₀ r) _ hfBound
  have hCut := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak) G
  have hClose := Metric.tendsto_nhds.mp hCut (ε / 3) (by positivity)
  filter_upwards [hClose] with n hn
  have h₁ := hDiff r (μ n : Measure V) (hExp n)
  have h₂ := hDiff r (ν : Measure V) hExpL
  change dist (∫ x, f₀ r x ∂(μ n : Measure V)) (∫ x, f₀ r x ∂(ν : Measure V)) < ε / 3 at hn
  calc
    _ ≤ dist (∫ x, f x ∂(μ n : Measure V)) (∫ x, f₀ r x ∂(μ n : Measure V)) +
        dist (∫ x, f₀ r x ∂(μ n : Measure V)) (∫ x, f x ∂(ν : Measure V)) := dist_triangle _ _ _
    _ ≤ c r * B + (dist (∫ x, f₀ r x ∂(μ n : Measure V)) (∫ x, f₀ r x ∂(ν : Measure V)) + c r * B) := by
      refine add_le_add h₁ ((dist_triangle _ (∫ x, f₀ r x ∂(ν : Measure V)) _).trans ?_)
      rw [dist_comm (∫ x, f₀ r x ∂(ν : Measure V))]
      exact add_le_add le_rfl h₂
    _ < ε := by linarith only [hn, show c r * B < ε / 3 from hr]

private theorem crossoverMixedCountFactorial_le_exponential (p x : V) {a : ℝ} (ha : 0 < a) :
    crossoverMixedCountFactorial p x ≤ (((∑ i, p i).factorial : ℝ) / a ^ (∑ i, p i)) *
      Real.exp (a * crossoverCountVectorSize x) := by
  let N := ∑ i, p i
  let S := crossoverCountVectorSize x
  have hS : 0 ≤ S := crossoverCountVectorSize_nonneg x
  have hFac : 0 < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  calc
    crossoverMixedCountFactorial p x ≤ ∏ i, S ^ p i := by
      apply Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
      intro i _
      have hPow : ((x i).descFactorial (p i) : ℝ) ≤ (x i : ℝ) ^ p i := by
        exact_mod_cast Nat.descFactorial_le_pow (x i) (p i)
      exact hPow.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Finset.single_le_sum
        (f := fun j ↦ (x j : ℝ)) (fun _ _ ↦ by positivity) (Finset.mem_univ i)) _)
    _ = S ^ N := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (N.factorial : ℝ) / a ^ N * Real.exp (a * S) := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (pow_pos ha N)).mpr
      rw [mul_comm, ← mul_pow, mul_comm (N.factorial : ℝ)]
      exact (div_le_iff₀ hFac).mp (Real.pow_div_factorial_le_exp (a * S) (mul_nonneg ha.le hS) N)

theorem tendsto_integral_crossoverMixedCountFactorial_of_exponentialBound
    (μ : ℕ → ProbabilityMeasure V) (ν : ProbabilityMeasure V) (hWeak : Tendsto μ atTop (𝓝 ν))
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hExp : ∀ n, (∫⁻ x, ENNReal.ofReal (Real.exp (a * crossoverCountVectorSize x)) ∂(μ n : Measure V)) ≤
      ENNReal.ofReal B) (p : V) :
    Tendsto (fun n ↦ ∫ x, crossoverMixedCountFactorial p x ∂(μ n : Measure V)) atTop
      (𝓝 (∫ x, crossoverMixedCountFactorial p x ∂(ν : Measure V))) :=
  tendsto_integral_crossoverCountFunction_of_exponentialBound μ ν hWeak ha hB hExp
    (crossoverMixedCountFactorial p) (C := ((∑ i, p i).factorial : ℝ) / (a / 2) ^ (∑ i, p i))
    (by positivity) (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
    (fun x ↦ crossoverMixedCountFactorial_le_exponential p x (half_pos ha))

set_option maxHeartbeats 3300000 in
theorem exists_crossoverCountLimit_of_factorialMomentLimits
    (μ : ℕ → ProbabilityMeasure V) {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hExp : ∀ n, (∫⁻ x, ENNReal.ofReal (Real.exp (a * crossoverCountVectorSize x)) ∂(μ n : Measure V)) ≤
      ENNReal.ofReal B)
    (F : V → ℝ)
    (hMoments : ∀ p : V, Tendsto (fun n ↦ ∫ x, crossoverMixedCountFactorial p x ∂(μ n : Measure V)) atTop
      (𝓝 (F p))) :
    ∃ ν : ProbabilityMeasure V, Tendsto μ atTop (𝓝 ν) ∧
      (∫⁻ x, ENNReal.ofReal (Real.exp (a * crossoverCountVectorSize x)) ∂(ν : Measure V)) ≤ ENNReal.ofReal B ∧
        ∀ p, (∫ x, crossoverMixedCountFactorial p x ∂(ν : Measure V)) = F p := by
  let g (x : V) := Real.exp (a * crossoverCountVectorSize x)
  have hTight : IsTightMeasureSet {((ν : ProbabilityMeasure V) : Measure V) | ν ∈ Set.range μ} := by
    apply isTightMeasureSet_crossoverCount_of_exponentialBound _ ha
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact hExp n
  have hCompact := isCompact_closure_of_isTightMeasureSet hTight
  have hLimits (s : ℕ → ℕ) (hs : Tendsto s atTop atTop) (ν : ProbabilityMeasure V)
      (hν : Tendsto (μ ∘ s) atTop (𝓝 ν)) :
      (∫⁻ x, ENNReal.ofReal (g x) ∂(ν : Measure V)) ≤ ENNReal.ofReal B ∧
        ∀ p, (∫ x, crossoverMixedCountFactorial p x ∂(ν : Measure V)) = F p := by
    refine ⟨lintegral_crossoverCount_exponentialMoment_le_of_tendsto _ ν hν a (fun n ↦ hExp (s n)), ?_⟩
    intro p
    exact tendsto_nhds_unique
      (tendsto_integral_crossoverMixedCountFactorial_of_exponentialBound (μ ∘ s) ν hν ha hB
        (fun n ↦ hExp (s n)) p) ((hMoments p).comp hs)
  obtain ⟨ν, _, s, hs, hSub⟩ := hCompact.tendsto_subseq (fun n ↦ subset_closure (mem_range_self n))
  obtain ⟨hνExp, hνMom⟩ := hLimits s hs.tendsto_atTop ν hSub
  refine ⟨ν, ?_, hνExp, hνMom⟩
  have hInt (ρ : ProbabilityMeasure V) (hρ : (∫⁻ x, ENNReal.ofReal (g x) ∂(ρ : Measure V)) ≤ ENNReal.ofReal B) :
      Integrable g (ρ : Measure V) :=
    (lintegral_ofReal_ne_top_iff_integrable Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun x ↦ Real.exp_nonneg _)).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hρ)
  apply tendsto_of_subseq_tendsto
  intro r hr
  obtain ⟨ρ, _, t, ht, hWeak⟩ := hCompact.tendsto_subseq
    (x := μ ∘ r) (fun n ↦ subset_closure (mem_range_self (r n)))
  obtain ⟨hρExp, hρMom⟩ := hLimits (r ∘ t) (hr.comp ht.tendsto_atTop) ρ hWeak
  have hEq : (ρ : Measure V) = (ν : Measure V) :=
    measure_eq_of_crossoverMixedCountFactorial_eq _ _ ha (hInt ρ hρExp) (hInt ν hνExp)
      (fun p ↦ (hρMom p).trans (hνMom p).symm)
  exact ⟨t, Subtype.ext hEq ▸ hWeak⟩

theorem exists_common_crossoverCountLimit_of_factorialMomentLimits
    (μ ν : ℕ → ProbabilityMeasure V) {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hExp₁ : ∀ n, (∫⁻ x, ENNReal.ofReal (Real.exp (a * crossoverCountVectorSize x)) ∂(μ n : Measure V)) ≤
      ENNReal.ofReal B)
    (hExp₂ : ∀ n, (∫⁻ x, ENNReal.ofReal (Real.exp (a * crossoverCountVectorSize x)) ∂(ν n : Measure V)) ≤
      ENNReal.ofReal B)
    (F : V → ℝ)
    (hMoments₁ : ∀ p : V, Tendsto (fun n ↦ ∫ x, crossoverMixedCountFactorial p x ∂(μ n : Measure V)) atTop
      (𝓝 (F p)))
    (hMoments₂ : ∀ p : V, Tendsto (fun n ↦ ∫ x, crossoverMixedCountFactorial p x ∂(ν n : Measure V)) atTop
      (𝓝 (F p))) :
    ∃ ρ : ProbabilityMeasure V, Tendsto μ atTop (𝓝 ρ) ∧ Tendsto ν atTop (𝓝 ρ) := by
  obtain ⟨ρ, h₁, hρExp, hρMom⟩ := exists_crossoverCountLimit_of_factorialMomentLimits μ ha hB hExp₁ F hMoments₁
  obtain ⟨η, h₂, hηExp, hηMom⟩ := exists_crossoverCountLimit_of_factorialMomentLimits ν ha hB hExp₂ F hMoments₂
  let g (x : V) := Real.exp (a * crossoverCountVectorSize x)
  have hInt (χ : ProbabilityMeasure V) (hχ : (∫⁻ x, ENNReal.ofReal (g x) ∂(χ : Measure V)) ≤ ENNReal.ofReal B) :
      Integrable g (χ : Measure V) :=
    (lintegral_ofReal_ne_top_iff_integrable Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun x ↦ Real.exp_nonneg _)).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hχ)
  have hEq : (η : Measure V) = (ρ : Measure V) :=
    measure_eq_of_crossoverMixedCountFactorial_eq _ _ ha (hInt η hηExp) (hInt ρ hρExp)
      (fun p ↦ (hηMom p).trans (hρMom p).symm)
  exact ⟨ρ, h₁, Subtype.ext hEq ▸ h₂⟩

end NHBandPoisson
