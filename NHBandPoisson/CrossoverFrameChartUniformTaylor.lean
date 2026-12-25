module

public import NHBandPoisson.CrossoverFrameChartRealActionRemainder
public import NHBandPoisson.CrossoverLocalTaylorBound
public import NHBandPoisson.CrossoverPolynomialRemainderUniqueness

/-! The computed frame-chart coefficients agree with the Fréchet
Taylor coefficients and therefore have a uniform fifth-order remainder. -/

@[expose] public noncomputable section

open Filter Polynomial Asymptotics
open scoped ContDiff Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "X" => HermitianMatrixCoordinates (k + 1)

def crossoverCorrectedFramePairAction (q : ℝ) (p : X × X) : ℝ :=
  ginibreFramePairAction q p + ((∑ i, p.2.1 i) - (∑ i, p.1.1 i)) / 3

theorem contDiffAt_crossoverCorrectedFramePairAction (q : ℝ) (n : ℕ∞ω) :
    ContDiffAt ℝ n (crossoverCorrectedFramePairAction (k := k) q) 0 := by
  have hCorrection : ContDiff ℝ n
      (fun p : X × X ↦ ((∑ i, p.2.1 i) - (∑ i, p.1.1 i)) / 3) := by fun_prop
  exact (contDiffAt_ginibreFramePairAction q n).add hCorrection.contDiffAt

theorem crossoverCorrectedFramePairAction_real_smul (q t : ℝ) (x y : X) :
    crossoverCorrectedFramePairAction q (t • (y, x)) =
      ginibreFramePairAction q (t • y, t • x) +
        (t / 3) * ((∑ i, x.1 i) - ∑ i, y.1 i) := by
  unfold crossoverCorrectedFramePairAction
  change ginibreFramePairAction q (t • y, t • x) +
    ((∑ i, t * x.1 i) - (∑ i, t * y.1 i)) / 3 = _
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

private theorem crossoverLocalTaylor_real_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (f : E → ℝ) (p : E) (t : ℝ) :
    crossoverLocalTaylor n f 0 (t • p) =
      ∑ j ∈ Finset.range (n + 1), t ^ j * ((j.factorial : ℝ)⁻¹ *
        iteratedFDeriv ℝ j f 0 (fun _ ↦ p)) := by
  unfold crossoverLocalTaylor
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h := (iteratedFDeriv ℝ j f 0).map_smul_univ (fun _ ↦ t) (fun _ ↦ p)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [h, smul_eq_mul, smul_eq_mul]
  ring

private theorem coeff_range_monomials {n j : ℕ} (hj : j < n) (c : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, monomial i (c i)).coeff j = c j := by
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Polynomial.coeff_monomial, hij]
  · intro h
    exact (h (Finset.mem_range.mpr hj)).elim

theorem trace_re_coeff_crossoverFrameChartActionPolynomial_eq_taylor
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (x y : X) {j : ℕ} (hj : j < 5) :
    ((crossoverFrameChartActionPolynomial q x y).coeff j).trace.re =
      (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j (crossoverCorrectedFramePairAction q)
        (0 : X × X) (fun _ ↦ (y, x)) := by
  let p : X × X := (y, x)
  let F := crossoverCorrectedFramePairAction (k := k) q
  let a (i : ℕ) := ((crossoverFrameChartActionPolynomial q x y).coeff i).trace.re
  let b (i : ℕ) := (i.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ i F 0 (fun _ ↦ p)
  let P : Polynomial ℝ := ∑ i ∈ Finset.range 5, monomial i (a i)
  let Q : Polynomial ℝ := ∑ i ∈ Finset.range 5, monomial i (b i)
  have hEval (c : ℕ → ℝ) (t : ℝ) :
      (∑ i ∈ Finset.range 5, monomial i (c i)).eval t =
        ∑ i ∈ Finset.range 5, t ^ i * c i := by
    simp_rw [Polynomial.eval_finsetSum, Polynomial.eval_monomial, mul_comm]
  have hP : (fun t : ℝ ↦ F (t • p) - P.eval t) =O[𝓝 0] (fun t ↦ t ^ 5) := by
    obtain ⟨C, hC⟩ := (isBigO_framePairAction_corrected_sub_degree_four hq hq' x y).isBigOWith
    refine IsBigO.of_bound C ?_
    filter_upwards [hC.bound] with t ht
    simpa only [F, p, P, a, hEval, crossoverCorrectedFramePairAction_real_smul,
      ← Complex.ofReal_pow, Complex.norm_real] using ht
  obtain ⟨r, hr, C, hC, hB⟩ := exists_crossoverLocalTaylor_error_le_at_zero 4 F
    (contDiffAt_crossoverCorrectedFramePairAction q 5)
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, ‖t • p‖ ≤ r := by
    have hCont : Continuous (fun t : ℝ ↦ ‖t • p‖) := by fun_prop
    have ht : Tendsto (fun t : ℝ ↦ ‖t • p‖) (𝓝 0) (𝓝 0) := by
      simpa only [zero_smul, norm_zero] using (hCont.continuousAt (x := 0)).tendsto
    exact ht.eventually_le_const hr
  have hQ : (fun t : ℝ ↦ F (t • p) - Q.eval t) =O[𝓝 0] (fun t ↦ t ^ 5) := by
    refine IsBigO.of_bound (C * ‖p‖ ^ 5) ?_
    filter_upwards [hNear] with t ht
    have h := hB (t • p) ht
    rw [crossoverLocalTaylor_real_smul, norm_smul, mul_pow] at h
    rw [show Q.eval t = ∑ i ∈ Finset.range 5, t ^ i * b i from hEval b t, norm_pow]
    exact h.trans_eq (by ring)
  have hDiff : (fun t : ℝ ↦ (P - Q).eval t) =O[𝓝 0] (fun t ↦ t ^ 5) := by
    refine (hQ.sub hP).congr_left fun t ↦ ?_
    rw [Polynomial.eval_sub]
    ring
  have hj' := coeff_eq_zero_of_polynomial_eval_isBigO_pow (P - Q) 5
    (hDiff.mono nhdsWithin_le_nhds) j hj
  rw [Polynomial.coeff_sub, show P.coeff j = a j from coeff_range_monomials hj a,
    show Q.coeff j = b j from coeff_range_monomials hj b] at hj'
  exact sub_eq_zero.mp hj'

theorem exists_crossoverFrameChartAction_uniform_fifth {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    ∃ r > 0, ∃ C ≥ 0, ∀ (x y : X) (t : ℝ), ‖t • (y, x)‖ ≤ r →
      |crossoverCorrectedFramePairAction q (t • (y, x)) -
        ∑ j ∈ Finset.range 5, t ^ j * ((crossoverFrameChartActionPolynomial q x y).coeff j).trace.re| ≤
        C * ‖t • (y, x)‖ ^ 5 := by
  let F := crossoverCorrectedFramePairAction (k := k) q
  obtain ⟨r, hr, C, hC, hB⟩ := exists_crossoverLocalTaylor_error_le_at_zero 4 F
    (contDiffAt_crossoverCorrectedFramePairAction q 5)
  refine ⟨r, hr, C, hC, fun x y t ht ↦ ?_⟩
  have h := hB (t • (y, x)) ht
  rw [crossoverLocalTaylor_real_smul, Real.norm_eq_abs] at h
  have hPoly : (∑ j ∈ Finset.range 5, t ^ j * ((crossoverFrameChartActionPolynomial q x y).coeff j).trace.re) =
      ∑ j ∈ Finset.range 5, t ^ j * ((j.factorial : ℝ)⁻¹ *
        iteratedFDeriv ℝ j F 0 (fun _ ↦ (y, x))) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [trace_re_coeff_crossoverFrameChartActionPolynomial_eq_taylor hq hq' x y
      (Finset.mem_range.mp hj)]
  rwa [← hPoly] at h

def crossoverFrameChartTaylorValue (q : ℝ) (x y : X) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 5, t ^ j * ((crossoverFrameChartActionPolynomial q x y).coeff j).trace.re

private theorem crossoverCorrectedFramePairAction_interpolate (q : ℝ) (p : X × X) :
    crossoverCorrectedFramePairAction q p =
      (1 - q) * crossoverCorrectedFramePairAction 0 p + q * crossoverCorrectedFramePairAction 1 p := by
  unfold crossoverCorrectedFramePairAction ginibreFramePairAction ginibrePositiveLocalAction
  ring

theorem trace_re_coeff_crossoverFrameChartActionPolynomial_interpolate
    (q : ℝ) (x y : X) (j : ℕ) :
    ((crossoverFrameChartActionPolynomial q x y).coeff j).trace.re =
      (1 - q) * ((crossoverFrameChartActionPolynomial 0 x y).coeff j).trace.re +
        q * ((crossoverFrameChartActionPolynomial 1 x y).coeff j).trace.re := by
  have hP : crossoverFrameChartActionPolynomial q x y =
      (1 - (q : ℂ)) • crossoverFrameChartActionPolynomial 0 x y +
        (q : ℂ) • crossoverFrameChartActionPolynomial 1 x y := by
    unfold crossoverFrameChartActionPolynomial crossoverAngularTracePolynomial
    push_cast
    module
  rw [hP, Polynomial.coeff_add, Polynomial.coeff_smul, Polynomial.coeff_smul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul]
  simp only [smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

private theorem crossoverFrameChartTaylorValue_interpolate (q : ℝ) (x y : X) (t : ℝ) :
    crossoverFrameChartTaylorValue q x y t =
      (1 - q) * crossoverFrameChartTaylorValue 0 x y t + q * crossoverFrameChartTaylorValue 1 x y t := by
  unfold crossoverFrameChartTaylorValue
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [trace_re_coeff_crossoverFrameChartActionPolynomial_interpolate]
  ring

theorem exists_crossoverFrameChartAction_uniform_fifth_all_q :
    ∃ r > 0, ∃ C ≥ 0, ∀ {q : ℝ}, 0 ≤ q → q ≤ 1 →
      ∀ (x y : X) (t : ℝ), ‖t • (y, x)‖ ≤ r →
        |crossoverCorrectedFramePairAction q (t • (y, x)) - crossoverFrameChartTaylorValue q x y t| ≤
          C * ‖t • (y, x)‖ ^ 5 := by
  obtain ⟨r₀, hr₀, C₀, hC₀, h₀⟩ := exists_crossoverFrameChartAction_uniform_fifth (k := k) le_rfl zero_le_one
  obtain ⟨r₁, hr₁, C₁, hC₁, h₁⟩ := exists_crossoverFrameChartAction_uniform_fifth (k := k) zero_le_one le_rfl
  let C := max C₀ C₁
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, C, hC₀.trans (le_max_left _ _), ?_⟩
  intro q hq hq' x y t ht
  let p : X × X := t • (y, x)
  let e (u : ℝ) := crossoverCorrectedFramePairAction u p - crossoverFrameChartTaylorValue u x y t
  have he : e q = (1 - q) * e 0 + q * e 1 := by
    unfold e
    rw [crossoverCorrectedFramePairAction_interpolate q, crossoverFrameChartTaylorValue_interpolate q]
    ring
  have hzero : |e 0| ≤ C * ‖p‖ ^ 5 :=
    (h₀ x y t (ht.trans (min_le_left _ _))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hone : |e 1| ≤ C * ‖p‖ ^ 5 :=
    (h₁ x y t (ht.trans (min_le_right _ _))).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  change |e q| ≤ _
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hq'), abs_of_nonneg hq]
  calc
    _ ≤ (1 - q) * (C * ‖p‖ ^ 5) + q * (C * ‖p‖ ^ 5) := by gcongr
    _ = _ := by change _ = C * ‖p‖ ^ 5; ring

theorem exists_crossoverCyclicFramePairAction_uniform_fifth :
    ∃ r > 0, ∃ C ≥ 0, ∀ {q : ℝ}, 0 ≤ q → q ≤ 1 →
      ∀ {I : Type} [Fintype I] (next : Equiv.Perm I) (x : I → X) (t : ℝ),
        (∀ i, ‖t • (x i, x (next i))‖ ≤ r) →
        |(∑ i, ginibreFramePairAction q (t • x i, t • x (next i))) -
          ∑ i, crossoverFrameChartTaylorValue q (x (next i)) (x i) t| ≤
          C * ∑ i, ‖t • (x i, x (next i))‖ ^ 5 := by
  obtain ⟨r, hr, C, hC, hBound⟩ := exists_crossoverFrameChartAction_uniform_fifth_all_q (k := k)
  refine ⟨r, hr, C, hC, ?_⟩
  intro q hq hq' I _ next x t ht
  let d (i : I) := ∑ j, (x i).1 j
  have hRotate : (∑ i, d (next i)) = ∑ i, d i := Equiv.sum_comp next d
  have hSum :
      (∑ i, crossoverCorrectedFramePairAction q (t • (x i, x (next i)))) =
        ∑ i, ginibreFramePairAction q (t • x i, t • x (next i)) := by
    simp_rw [crossoverCorrectedFramePairAction_real_smul, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib]
    change _ + (t / 3) * ((∑ i, d (next i)) - ∑ i, d i) = _
    rw [hRotate, sub_self, mul_zero, add_zero]
  rw [← hSum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hBound hq hq' (x (next i)) (x i) t (ht i)

end NHBandPoisson
