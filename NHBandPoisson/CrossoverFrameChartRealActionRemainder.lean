module

public import NHBandPoisson.CrossoverFrameChartActionRemainder

/-! The Taylor expansion in the logarithmic frame coordinates applies
to the real action used in the positive frame likelihood. -/

@[expose] public noncomputable section

open Filter Matrix Polynomial Asymptotics
open scoped Matrix.Norms.Elementwise Topology ComplexConjugate

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "X" => HermitianMatrixCoordinates k

theorem isHermitian_crossoverFrameChartGramDeviation (x y : X) (t : ℝ) :
    (crossoverFrameChartGramDeviation x y t).IsHermitian := by
  unfold crossoverFrameChartGramDeviation
  exact (((isHermitian_mul_conjTranspose_self _).add isHermitian_one).add
    (isHermitian_mul_conjTranspose_self _)).smul
      (show IsSelfAdjoint (1 / 3 : ℂ) by
        rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by norm_num]
        exact (Complex.im_eq_zero_iff_isSelfAdjoint _).mp (Complex.ofReal_im _))
    |>.sub isHermitian_one

private theorem re_crossoverComplexDeviationAction_eq_real {q : ℝ}
    (E : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (hE : E.IsHermitian)
    (hPos : 0 < ((1 + E).det).re) :
    (crossoverComplexDeviationAction q E).re = ginibrePositiveLocalAction q E := by
  have hHerm : (1 + E).IsHermitian := isHermitian_one.add hE
  have hConj : conj ((1 + E).det) = (1 + E).det := by
    have h := congrArg Matrix.det hHerm.eq
    rwa [Matrix.det_conjTranspose] at h
  have hIm : ((1 + E).det).im = 0 := by
    have h := congrArg Complex.im hConj
    rw [Complex.conj_im] at h
    linarith
  have hReal : (((1 + E).det.re : ℝ) : ℂ) = (1 + E).det := by
    apply Complex.ext
    · rfl
    · simp [hIm]
  unfold crossoverComplexDeviationAction ginibrePositiveLocalAction
  have hLog : (Complex.log (1 + E).det).re = Real.log (1 + E).det.re := by
    conv_lhs => rw [← hReal, ← Complex.ofReal_log hPos.le, Complex.ofReal_re]
  simp only [Complex.add_re, hLog, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

theorem eventually_re_crossoverFrameChartAction_eq_framePairAction (q : ℝ)
    (x y : HermitianMatrixCoordinates (k + 1)) :
    ∀ᶠ t : ℝ in 𝓝 0,
      (crossoverFrameChartAction q x y t).re =
        ginibreFramePairAction q (t • y, t • x) +
          (t / 3) * ((∑ i, x.1 i) - (∑ i, y.1 i)) := by
  let D := crossoverFrameChartGramDeviation x y
  have hCast : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto
  have hD : Tendsto D (𝓝 0) (𝓝 0) := (isBigO_crossoverFrameChartGramDeviation x y).trans_tendsto hCast
  have hSum : Tendsto (fun t ↦ 1 + D t) (𝓝 0) (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hD
  have hCont : Continuous (fun E : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ ↦ E.det.re) :=
    Complex.continuous_re.comp continuous_id.matrix_det
  have hDet : Tendsto (fun t ↦ (1 + D t).det.re) (𝓝 0) (𝓝 1) := by
    have hOne : ((1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ).det).re = 1 := by simp
    rw [← hOne]
    exact (hCont.continuousAt (x := 1)).tendsto.comp hSum
  filter_upwards [hDet (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t hPos
  unfold crossoverFrameChartAction ginibreFramePairAction
  rw [Complex.add_re, re_crossoverComplexDeviationAction_eq_real _
    (isHermitian_crossoverFrameChartGramDeviation x y t) hPos,
    crossoverFrameChartGramDeviation_eq_framePairDeviation,
    complex_log_det_ginibreFrameTriangular_real_smul, complex_log_det_ginibreFrameTriangular_real_smul]
  norm_num [Complex.mul_re, Complex.sub_re, Complex.sub_im]
  ring

theorem isBigO_framePairAction_corrected_sub_degree_four {q : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1) (x y : HermitianMatrixCoordinates (k + 1)) :
    (fun t : ℝ ↦ ginibreFramePairAction q (t • y, t • x) +
      (t / 3) * ((∑ i, x.1 i) - (∑ i, y.1 i)) -
      ∑ j ∈ Finset.range 5, t ^ j * ((crossoverFrameChartActionPolynomial q x y).coeff j).trace.re)
      =O[𝓝 0] (fun t ↦ (t : ℂ) ^ 5) := by
  obtain ⟨C, hC⟩ := (isBigO_crossoverFrameChartAction_sub_degree_four hq hq' x y).isBigOWith
  refine IsBigO.of_bound C ?_
  filter_upwards [hC.bound, eventually_re_crossoverFrameChartAction_eq_framePairAction q x y] with t ht hRe
  rw [← hRe]
  refine (show ‖_‖ ≤ ‖_‖ from ?_).trans ht
  have h := Complex.abs_re_le_norm (crossoverFrameChartAction q x y t -
    ∑ j ∈ Finset.range 5, (t : ℂ) ^ j * ((crossoverFrameChartActionPolynomial q x y).coeff j).trace)
  simpa only [Real.norm_eq_abs, Complex.sub_re, Complex.re_sum, ← Complex.ofReal_pow,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using h

theorem isBigO_cyclicFramePairAction_sub_degree_four {q : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1) {I : Type*} [Fintype I]
    (next : Equiv.Perm I) (x : I → HermitianMatrixCoordinates (k + 1)) :
    (fun t : ℝ ↦ (∑ i, ginibreFramePairAction q (t • x i, t • x (next i))) -
      ∑ i, ∑ j ∈ Finset.range 5, t ^ j *
        ((crossoverFrameChartActionPolynomial q (x (next i)) (x i)).coeff j).trace.re)
      =O[𝓝 0] (fun t ↦ (t : ℂ) ^ 5) := by
  let d (i : I) := ∑ j, (x i).1 j
  have hRotate : (∑ i, d (next i)) = ∑ i, d i := Equiv.sum_comp next d
  have h := IsBigO.sum (s := Finset.univ)
    (fun i _ ↦ isBigO_framePairAction_corrected_sub_degree_four hq hq' (x (next i)) (x i))
  refine h.congr_left fun t ↦ ?_
  simp only [Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  change (_ + (t / 3) * ((∑ i, d (next i)) - ∑ i, d i)) - _ = _
  rw [hRotate, sub_self, mul_zero, add_zero]

end NHBandPoisson
