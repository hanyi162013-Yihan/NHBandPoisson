module

public import NHBandPoisson.CrossoverCountVectorMomentTransport
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Choose.Multinomial

/-! Exponential count bounds turn equality of factorial moments into
equality of the finite-dimensional count laws. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

private theorem complexMGF_mul_I_eq_of_integral_pow_eq {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (μ ν : Measure Ω) {b : ℝ} (hb : 0 < b)
    (hμ : Ioo (-b) b ⊆ integrableExpSet X μ) (hν : Ioo (-b) b ⊆ integrableExpSet X ν)
    (hPow : ∀ n : ℕ, ∫ x, X x ^ n ∂μ = ∫ x, X x ^ n ∂ν) (t : ℝ) :
    complexMGF X μ ((t : ℂ) * Complex.I) = complexMGF X ν ((t : ℂ) * Complex.I) := by
  let D := Complex.re ⁻¹' Ioo (-b) b
  have hD : Convex ℝ D := (convex_Ioo (-b) b).linear_preimage Complex.reCLM.toLinearMap
  have h0 : (0 : ℂ) ∈ D := by simp [D, hb]
  have hIt : (t : ℂ) * Complex.I ∈ D := by simp [D, Complex.mul_re, hb]
  have hU : Ioo (-b) b ⊆ interior (integrableExpSet X μ) := interior_maximal hμ isOpen_Ioo
  have hV : Ioo (-b) b ⊆ interior (integrableExpSet X ν) := interior_maximal hν isOpen_Ioo
  have hf : AnalyticOnNhd ℂ (complexMGF X μ) D := analyticOnNhd_complexMGF.mono (preimage_mono hU)
  have hg : AnalyticOnNhd ℂ (complexMGF X ν) D := analyticOnNhd_complexMGF.mono (preimage_mono hV)
  have hDeriv (n : ℕ) : iteratedDeriv n (complexMGF X μ) 0 = iteratedDeriv n (complexMGF X ν) 0 := by
    rw [iteratedDeriv_complexMGF (hU h0), iteratedDeriv_complexMGF (hV h0)]
    simp only [zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_pow, integral_complex_ofReal, hPow]
  have hAnalytic := (hf 0 h0).fun_sub (hg 0 h0)
  have hFlat : analyticOrderAt (fun z ↦ complexMGF X μ z - complexMGF X ν z) 0 = ⊤ := by
    apply top_unique
    apply ENat.forall_natCast_le_iff_le.mp
    intro n _
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hAnalytic).mpr
    intro j _
    rw [iteratedDeriv_fun_sub (hf 0 h0).contDiffAt (hg 0 h0).contDiffAt, hDeriv, sub_self]
  have hLocal : complexMGF X μ =ᶠ[𝓝 (0 : ℂ)] complexMGF X ν := by
    filter_upwards [analyticOrderAt_eq_top.mp hFlat] with z hz
    exact sub_eq_zero.mp hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hD.isPreconnected h0 hLocal hIt

variable {I : Type*} [Fintype I]
local notation "V" => I → ℕ

def crossoverMixedCountFactorial (p x : V) : ℝ := ∏ i, ((x i).descFactorial (p i) : ℝ)

private def mixedCountPower (p x : V) : ℝ := ∏ i, (x i : ℝ) ^ p i

private theorem mixedCountPower_le_size (p x : V) :
    mixedCountPower p x ≤ crossoverCountVectorSize x ^ (∑ i, p i) := by
  unfold mixedCountPower
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
  intro i _
  apply pow_le_pow_left₀ (by positivity)
  exact Finset.single_le_sum (f := fun j ↦ (x j : ℝ)) (fun _ _ ↦ by positivity) (Finset.mem_univ i)

private theorem integrable_countPower_of_exp (μ : Measure V) {a : ℝ} (ha : 0 < a)
    (hExp : Integrable (fun x : V ↦ Real.exp (a * crossoverCountVectorSize x)) μ) (p : ℕ) :
    Integrable (fun x : V ↦ crossoverCountVectorSize x ^ p) μ := by
  let C := (p.factorial : ℝ) / a ^ p
  apply (hExp.const_mul C).mono' Measurable.of_discrete.aestronglyMeasurable
  refine ae_of_all _ fun x ↦ ?_
  let s := crossoverCountVectorSize x
  have hs : 0 ≤ s := crossoverCountVectorSize_nonneg x
  have hfac : 0 < (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
  have hPow := Real.pow_div_factorial_le_exp (a * s) (mul_nonneg ha.le hs) p
  have h₁ := (div_le_iff₀ hfac).mp hPow
  change ‖s ^ p‖ ≤ C * Real.exp (a * s)
  unfold C
  rw [Real.norm_of_nonneg (pow_nonneg hs p), div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos ha p)).mpr
  calc
    s ^ p * a ^ p = (a * s) ^ p := by rw [mul_pow, mul_comm]
    _ ≤ (p.factorial : ℝ) * Real.exp (a * s) := h₁.trans_eq (mul_comm _ _)

private theorem integrable_mixedCountPower_of_exp (μ : Measure V) {a : ℝ} (ha : 0 < a)
    (hExp : Integrable (fun x : V ↦ Real.exp (a * crossoverCountVectorSize x)) μ) (p : V) :
    Integrable (mixedCountPower p) μ := by
  apply (integrable_countPower_of_exp μ ha hExp (∑ i, p i)).mono' Measurable.of_discrete.aestronglyMeasurable
  refine ae_of_all _ fun x ↦ ?_
  have hNonneg : 0 ≤ mixedCountPower p x := Finset.prod_nonneg fun _ _ ↦ by positivity
  rw [Real.norm_of_nonneg hNonneg]
  exact mixedCountPower_le_size p x

theorem integrable_crossoverMixedCountFactorial_of_exp (μ : Measure V) {a : ℝ} (ha : 0 < a)
    (hExp : Integrable (fun x : V ↦ Real.exp (a * crossoverCountVectorSize x)) μ) (p : V) :
    Integrable (crossoverMixedCountFactorial p) μ := by
  apply (integrable_mixedCountPower_of_exp μ ha hExp p).mono' Measurable.of_discrete.aestronglyMeasurable
  refine ae_of_all _ fun x ↦ ?_
  have hNonneg : 0 ≤ crossoverMixedCountFactorial p x := Finset.prod_nonneg fun _ _ ↦ by positivity
  rw [Real.norm_of_nonneg hNonneg]
  unfold crossoverMixedCountFactorial mixedCountPower
  exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ by
    exact_mod_cast Nat.descFactorial_le_pow (x i) (p i)

private theorem integral_mixedCountPower_eq_of_factorial (μ ν : Measure V) {a : ℝ} (ha : 0 < a)
    (hμ : Integrable (fun x : V ↦ Real.exp (a * crossoverCountVectorSize x)) μ)
    (hν : Integrable (fun x : V ↦ Real.exp (a * crossoverCountVectorSize x)) ν)
    (hFac : ∀ p : V, ∫ x, crossoverMixedCountFactorial p x ∂μ = ∫ x, crossoverMixedCountFactorial p x ∂ν)
    (p : V) : ∫ x, mixedCountPower p x ∂μ = ∫ x, mixedCountPower p x ∂ν := by
  classical
  let T := ∀ i : I, Fin (p i + 1)
  let f (t : T) (x : V) := (∏ i, (Nat.stirlingSecond (p i) (t i) : ℝ)) *
    crossoverMixedCountFactorial (fun i ↦ (t i).val) x
  have hExpand (x : V) : mixedCountPower p x = ∑ t : T, f t x := by
    have hPow (i : I) : (x i : ℝ) ^ p i = ∑ j : Fin (p i + 1),
        (Nat.stirlingSecond (p i) j : ℝ) * ((x i).descFactorial j : ℝ) := by
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
        (Nat.stirlingSecond (p i) j : ℝ) * ((x i).descFactorial j : ℝ))]
      exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial (x i) (p i)
    unfold mixedCountPower
    simp_rw [hPow]
    rw [Fintype.prod_sum]
    simp only [f, crossoverMixedCountFactorial, Finset.prod_mul_distrib]
    rfl
  have hI (ρ : Measure V) (hρ : Integrable (fun x : V ↦ Real.exp (a * crossoverCountVectorSize x)) ρ)
      (t : T) : Integrable (f t) ρ :=
    (integrable_crossoverMixedCountFactorial_of_exp ρ ha hρ (fun i ↦ (t i).val)).const_mul _
  simp_rw [hExpand]
  rw [integral_finsetSum _ (fun t _ ↦ hI μ hμ t), integral_finsetSum _ (fun t _ ↦ hI ν hν t)]
  apply Finset.sum_congr rfl
  intro t _
  unfold f
  rw [integral_const_mul, integral_const_mul, hFac]

set_option maxHeartbeats 2600000 in
theorem measure_eq_of_crossoverMixedCountFactorial_eq (μ ν : Measure V)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {a : ℝ} (ha : 0 < a)
    (hμ : Integrable (fun x : V ↦ Real.exp (a * crossoverCountVectorSize x)) μ)
    (hν : Integrable (fun x : V ↦ Real.exp (a * crossoverCountVectorSize x)) ν)
    (hFac : ∀ p : V, ∫ x, crossoverMixedCountFactorial p x ∂μ = ∫ x, crossoverMixedCountFactorial p x ∂ν) :
    μ = ν := by
  classical
  let e (x : V) (i : I) := (x i : ℝ)
  have he : MeasurableEmbedding e := by
    refine ⟨?_, Measurable.of_discrete, fun s _ ↦ ((Set.to_countable s).image e).measurableSet⟩
    intro x y h
    funext i
    have hi : (x i : ℝ) = (y i : ℝ) := congrFun h i
    exact_mod_cast hi
  apply he.map_injective
  have : IsProbabilityMeasure (μ.map e) := (Measure.isProbabilityMeasure_map_iff he.measurable.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν.map e) := (Measure.isProbabilityMeasure_map_iff he.measurable.aemeasurable).mpr inferInstance
  apply Measure.ext_of_charFunDual
  funext L
  let w (i : I) := L (Pi.single i (1 : ℝ))
  let S := crossoverCountVectorSize (I := I)
  let T := L ∘ e
  let b := 1 + ∑ i, |w i|
  have hb : 0 < b := by unfold b; positivity
  have hT (x : V) : T x = ∑ i, w i * (x i : ℝ) := by
    have heq : e x = ∑ i, (x i : ℝ) • Pi.single i (1 : ℝ) := by
      funext j
      simp [e, Finset.sum_apply, Pi.single_apply, mul_ite]
    unfold T
    rw [Function.comp_apply, heq, map_sum]
    simp only [map_smul, smul_eq_mul, w]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hAbsT (x : V) : |T x| ≤ b * S x := by
    rw [hT]
    calc
      _ ≤ ∑ i, |w i * (x i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |w i| * S x := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (x i) : 0 ≤ (x i : ℝ))]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun j ↦ (x j : ℝ)) (fun _ _ ↦ by positivity) (Finset.mem_univ i))
          (abs_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        apply mul_le_mul_of_nonneg_right _ (crossoverCountVectorSize_nonneg x)
        unfold b
        linarith
  have hExp (ρ : Measure V) (hρ : Integrable (fun x : V ↦ Real.exp (a * S x)) ρ) :
      Ioo (-(a / b)) (a / b) ⊆ integrableExpSet T ρ := by
    intro t ht
    change Integrable (fun x : V ↦ Real.exp (t * T x)) ρ
    apply hρ.mono' Measurable.of_discrete.aestronglyMeasurable
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_exp.mpr
    have ht' : |t| ≤ a / b := (abs_lt.mpr ht).le
    calc
      t * T x ≤ |t * T x| := le_abs_self _
      _ = |t| * |T x| := abs_mul _ _
      _ ≤ (a / b) * (b * S x) := mul_le_mul ht' (hAbsT x) (abs_nonneg _)
        (div_nonneg ha.le hb.le)
      _ = a * S x := by rw [← mul_assoc, div_mul_cancel₀ _ hb.ne']
  have hPowers (n : ℕ) : ∫ x, T x ^ n ∂μ = ∫ x, T x ^ n ∂ν := by
    let c (p : V) := (Nat.multinomial Finset.univ p : ℝ) * ∏ i, w i ^ p i
    let g (p x : V) := c p * mixedCountPower p x
    have hExpand (x : V) : T x ^ n = ∑ p ∈ Finset.piAntidiag Finset.univ n, g p x := by
      rw [hT, Finset.sum_pow_eq_sum_piAntidiag]
      simp only [g, c, mixedCountPower, mul_pow, Finset.prod_mul_distrib, mul_assoc]
    have hI (ρ : Measure V) (hρ : Integrable (fun x : V ↦ Real.exp (a * S x)) ρ) (p : V) :
        Integrable (g p) ρ := (integrable_mixedCountPower_of_exp ρ ha hρ p).const_mul _
    simp_rw [hExpand]
    rw [integral_finsetSum _ (fun p _ ↦ hI μ hμ p), integral_finsetSum _ (fun p _ ↦ hI ν hν p)]
    apply Finset.sum_congr rfl
    intro p _
    unfold g
    rw [integral_const_mul, integral_const_mul, integral_mixedCountPower_eq_of_factorial μ ν ha hμ hν hFac]
  have hComplex := complexMGF_mul_I_eq_of_integral_pow_eq T μ ν (div_pos ha hb) (hExp μ hμ) (hExp ν hν)
    hPowers 1
  have hTest : Continuous (fun y : I → ℝ ↦ Complex.exp ((L y : ℂ) * Complex.I)) := by fun_prop
  rw [charFunDual_apply, charFunDual_apply, integral_map he.measurable.aemeasurable hTest.measurable.aestronglyMeasurable,
    integral_map he.measurable.aemeasurable hTest.measurable.aestronglyMeasurable]
  simpa only [complexMGF, Complex.ofReal_one, one_mul, mul_comm Complex.I, T, Function.comp_apply] using hComplex

end NHBandPoisson
