module

public import NHBandPoisson.CrossoverArcCompanionRegularEnvelope
public import NHBandPoisson.GinibreDiagonalIntervalExponential
public import Mathlib.Analysis.MeanInequalitiesPow

/-! All fixed power moments of the spatial factorial envelope are uniform
under the centered tangent Gaussian at bounded aspect ratio. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

private theorem factorial_partial_sum_le_exp {κ : ℝ} (hκ : 0≤κ) (d : ℕ) :
    (∑ p∈Finset.range (d+1), κ^p/(p.factorial:ℝ)) ≤ Real.exp κ := by
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  exact (Real.summable_pow_div_factorial κ).sum_le_tsum _ (fun p _ ↦ by positivity)

private theorem pow_sum_weights_le {I : Type*} (S : Finset I) (c v : I → ℝ)
    (hc : ∀ i∈S, 0≤c i) (hv : ∀ i∈S, 0≤v i) (hM : 1≤∑ i∈S,c i) (n : ℕ) :
    (∑ i∈S,c i*v i)^n ≤ (∑ i∈S,c i)^n*∑ i∈S,c i*(v i)^n := by
  let M := ∑ i∈S,c i
  have hpos : 0<M := zero_lt_one.trans_le hM
  let u (i : I) := c i/M
  have hu : ∑ i∈S,u i=1 := by unfold u; rw [← Finset.sum_div,div_self hpos.ne']
  have hj := Real.pow_arith_mean_le_arith_mean_pow S u v (fun i hi ↦ div_nonneg (hc i hi) hpos.le) hu hv n
  have hEq (i : I) : c i*v i=M*(u i*v i) := by unfold u; field_simp
  calc
    _ = M^n*(∑ i∈S,u i*v i)^n := by simp_rw [hEq]; rw [← Finset.mul_sum,mul_pow]
    _ ≤ M^n*∑ i∈S,u i*(v i)^n := mul_le_mul_of_nonneg_left hj (pow_nonneg hpos.le _)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hpos.le _)
      exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (div_le_self (hc i hi) hM) (pow_nonneg (hv i hi) _)

theorem exists_integral_pow_crossoverArcCompanionGradeEnvelope_le (T K : ℝ)
    (n : ℕ) : ∃ M>0, ∀ (l d : ℕ) {W κ : ℝ}, 0<W → (l+1:ℝ)/W≤T → 0≤κ → κ≤K →
      let μ := ginibreScalarTangentFreeLaw l 0 W
      let F := crossoverArcCompanionGradeEnvelope (l:=l) d κ
      Integrable (fun x ↦ (F x)^n) μ ∧ (∫ x,(F x)^n ∂μ)≤M := by
  obtain ⟨C,hC,D,hD,H⟩ := exists_integral_exp_ginibreScalarDiagonalIntervalSupport_le (δ:=1) zero_lt_one le_rfl
  let s := (n:ℝ)
  let A := Real.exp (C*(6*s)*Real.sqrt T+D*(6*s)^2*T)
  let B := Real.exp (D*(2*s)^2*T)
  let V := Real.exp (C*(2*s)*Real.sqrt T)
  refine ⟨(Real.exp K)^n*(A+B)*Real.exp (K*V),by unfold A B; positivity,?_⟩
  intro l d W κ hW htime hκ hκK μ F
  let S := Finset.range (d+1)
  let c (p : ℕ) := κ^p/(p.factorial:ℝ)
  let I (p : ℕ) := ginibreScalarDiagonalIntervalSupport (n:=l) p
  let E (p : ℕ) (x : Fin l → ℝ) := Real.exp (3*I 1 x+I p x)
  have hs : 0≤s := Nat.cast_nonneg _
  have hc (p : ℕ) : 0≤c p := by unfold c; positivity
  have hV : 1≤V := Real.one_le_exp (by unfold s; positivity)
  have hMom (p : ℕ) (t : ℝ) (ht : 0≤t) :
      Integrable (fun x ↦ Real.exp (t*I p x)) μ ∧
        (∫ x, Real.exp (t*I p x) ∂μ)≤Real.exp (C*t*p*Real.sqrt T+D*t^2*T) := by
    have h := H l (q:=0) le_rfl (by norm_num) hW p ht
    exact ⟨h.1,h.2.trans (Real.exp_le_exp.mpr (add_le_add
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htime) (by positivity))
      (mul_le_mul_of_nonneg_left htime (by positivity))))⟩
  have hGrade (p : ℕ) : Integrable (fun x ↦ (E p x)^n) μ ∧
      (∫ x,(E p x)^n ∂μ) ≤ (A+B)*V^p := by
    obtain ⟨hi₁,h₁⟩ := hMom 1 (6*s) (by positivity)
    obtain ⟨hi₂,h₂⟩ := hMom p (2*s) (by positivity)
    let G (x : Fin l → ℝ) := Real.exp (6*s*I 1 x)+Real.exp (2*s*I p x)
    have hG : Integrable G μ := hi₁.add hi₂
    have hmeas : Measurable (E p) := ((((measurable_ginibreScalarDiagonalIntervalSupport 1).const_mul 3).add
      (measurable_ginibreScalarDiagonalIntervalSupport p)).exp)
    have hPt (x) : (E p x)^n ≤ G x := by
      unfold E G
      rw [← Real.exp_nat_mul]
      by_cases h : 3*I 1 x≤I p x
      · refine (Real.exp_le_exp.mpr ?_).trans (le_add_of_nonneg_left (Real.exp_nonneg _))
        change s*_≤_
        nlinarith only [mul_le_mul_of_nonneg_left h hs]
      · refine (Real.exp_le_exp.mpr ?_).trans (le_add_of_nonneg_right (Real.exp_nonneg _))
        change s*_≤_
        nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h) hs]
    have hI : Integrable (fun x ↦ (E p x)^n) μ := hG.mono' (hmeas.pow_const n).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (pow_nonneg (Real.exp_nonneg _) _)]; exact hPt x)
    refine ⟨hI,(integral_mono hI hG hPt).trans ?_⟩
    unfold G
    rw [integral_add hi₁ hi₂]
    have h₁' : (∫ x,Real.exp (6*s*I 1 x) ∂μ)≤A := by simpa [A] using h₁
    have h₂' : (∫ x,Real.exp (2*s*I p x) ∂μ)≤B*V^p := by
      refine h₂.trans_eq ?_
      unfold B V
      rw [← Real.exp_nat_mul,← Real.exp_add]; congr 1; ring
    rw [add_mul]
    exact add_le_add (h₁'.trans (le_mul_of_one_le_right (Real.exp_nonneg _) (one_le_pow₀ hV))) h₂'
  have hsum : 1≤∑ p∈S,c p := by
    have h := Finset.single_le_sum (s:=S) (f:=c) (fun p _ ↦ hc p) (show 0∈S from Finset.mem_range.mpr (Nat.succ_pos _))
    simpa only [c,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one] using h
  have hsum' : (∑ p∈S,c p)≤Real.exp K := (factorial_partial_sum_le_exp hκ d).trans (Real.exp_le_exp.mpr hκK)
  let G (x : Fin l → ℝ) := (Real.exp K)^n*(∑ p∈S,c p*(E p x)^n)
  have hGi (p : ℕ) : Integrable (fun x ↦ c p*(E p x)^n) μ := (hGrade p).1.const_mul _
  have hG : Integrable G μ := (integrable_finsetSum S (fun p _ ↦ hGi p)).const_mul _
  have hPt (x) : (F x)^n≤G x := (pow_sum_weights_le S c (fun p ↦ E p x) (fun p _ ↦ hc p)
    (fun _ _ ↦ Real.exp_nonneg _) hsum n).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (zero_le_one.trans hsum) hsum' n) (Finset.sum_nonneg fun p _ ↦
        mul_nonneg (hc p) (pow_nonneg (Real.exp_nonneg _) _)))
  have hMeas : Measurable F := Finset.measurable_fun_sum S fun p _ ↦
    (((((measurable_ginibreScalarDiagonalIntervalSupport 1).const_mul 3).add
      (measurable_ginibreScalarDiagonalIntervalSupport p)).exp).const_mul (c p))
  have hF (x) : 0≤F x := Finset.sum_nonneg fun p _ ↦ mul_nonneg (hc p) (Real.exp_nonneg _)
  have hFi : Integrable (fun x ↦ (F x)^n) μ := hG.mono' (hMeas.pow_const n).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (pow_nonneg (hF x) _)]; exact hPt x)
  refine ⟨hFi,(integral_mono hFi hG hPt).trans ?_⟩
  unfold G
  rw [integral_const_mul,integral_finsetSum S (fun p _ ↦ hGi p)]
  simp_rw [integral_const_mul]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ p∈S,c p*((A+B)*V^p) := Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hGrade p).2 (hc p)
    _ = (A+B)*∑ p∈S,(κ*V)^p/(p.factorial:ℝ) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _
      unfold c
      rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((factorial_partial_sum_le_exp (mul_nonneg hκ (zero_le_one.trans hV)) d).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκK (zero_le_one.trans hV)))) (by unfold A B; positivity)

end NHBandPoisson
