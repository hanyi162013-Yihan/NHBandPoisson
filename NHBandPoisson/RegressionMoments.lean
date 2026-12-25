module

public import NHBandPoisson.CircularGaussianMoments
public import NHBandPoisson.GaussianRegression
public import Mathlib.Probability.Independence.Integration

/-! Row moments for centered independent complex Gaussian coordinates. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ComplexConjugate

namespace NHBandPoisson

variable {J : Type*} [Fintype J]

theorem memLp_two_gaussianRowAction (σ : ℝ≥0) (a : J → ℂ) :
    MemLp (gaussianRowAction a) 2 (Measure.pi fun _ : J ↦ circularGaussian σ) := by
  let μ := Measure.pi fun _ : J ↦ circularGaussian σ
  have he : μ.map (gaussianRowAction a) =
      circularGaussian (∑ j, σ * ‖a j‖₊ ^ 2) := circularGaussian_weighted_sum _ _
  apply (memLp_map_measure_iff (g := fun z : ℂ ↦ z) measurable_id.aestronglyMeasurable
    (continuous_gaussianRowAction a).measurable.aemeasurable).1
  rw [he]
  exact memLp_two_id_circularGaussian _

theorem integral_gaussianRowAction (σ : ℝ≥0) (a : J → ℂ) :
    (∫ x, gaussianRowAction a x ∂(Measure.pi fun _ : J ↦ circularGaussian σ)) = 0 := by
  let μ := Measure.pi fun _ : J ↦ circularGaussian σ
  have he : μ.map (gaussianRowAction a) =
      circularGaussian (∑ j, σ * ‖a j‖₊ ^ 2) := circularGaussian_weighted_sum _ _
  have hi := integral_map (μ := μ) (f := fun z : ℂ ↦ z)
    (continuous_gaussianRowAction a).measurable.aemeasurable measurable_id.aestronglyMeasurable
  rw [he, integral_id_circularGaussian] at hi
  exact hi.symm

private theorem memLp_two_circularGaussian_eval (σ : ℝ≥0) (j : J) :
    MemLp (fun x : J → ℂ ↦ x j) 2 (Measure.pi fun _ : J ↦ circularGaussian σ) := by
  let μ : J → Measure ℂ := fun _ ↦ circularGaussian σ
  have he := (measurePreserving_eval μ j).map_eq
  apply (memLp_map_measure_iff (g := fun z : ℂ ↦ z) measurable_id.aestronglyMeasurable
    (measurable_pi_apply j).aemeasurable).1
  rw [he]
  exact memLp_two_id_circularGaussian σ

private theorem integral_circularGaussian_eval (σ : ℝ≥0) (j : J) :
    (∫ x : J → ℂ, x j ∂(Measure.pi fun _ : J ↦ circularGaussian σ)) = 0 := by
  let μ : J → Measure ℂ := fun _ ↦ circularGaussian σ
  have he := integral_map (μ := Measure.pi μ) (f := fun z : ℂ ↦ z)
    (measurable_pi_apply j).aemeasurable measurable_id.aestronglyMeasurable
  rw [(measurePreserving_eval μ j).map_eq, show μ j = circularGaussian σ from rfl,
    integral_id_circularGaussian] at he
  exact he.symm

omit [Fintype J] in
theorem memLp_two_conj_complex {m : MeasurableSpace J} {μ : Measure J} {f : J → ℂ}
    (h : MemLp f 2 μ) : MemLp (fun x ↦ conj (f x)) 2 μ := by
  have hg : AEStronglyMeasurable (fun x ↦ conj (f x)) μ :=
    Complex.continuous_conj.comp_aestronglyMeasurable h.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hg).2
  simp only [Complex.norm_conj]
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h

private theorem integrable_circularGaussian_eval_mul_conj (σ : ℝ≥0) (j k : J) :
    Integrable (fun x : J → ℂ ↦ x j * conj (x k)) (Measure.pi fun _ : J ↦ circularGaussian σ) :=
  (memLp_two_circularGaussian_eval σ j).integrable_mul
    (memLp_two_conj_complex (memLp_two_circularGaussian_eval σ k))

theorem integral_circularGaussian_eval_mul_conj [DecidableEq J] (σ : ℝ≥0) (j k : J) :
    (∫ x : J → ℂ, x j * conj (x k) ∂(Measure.pi fun _ : J ↦ circularGaussian σ)) =
      if j = k then ((2 * (σ : ℝ) : ℝ) : ℂ) else 0 := by
  let μ : J → Measure ℂ := fun _ ↦ circularGaussian σ
  by_cases h : j = k
  · subst k
    rw [ite_eq_left rfl]
    have he := integral_map (μ := Measure.pi μ) (f := fun z : ℂ ↦ z * conj z)
      (measurable_pi_apply j).aemeasurable (by fun_prop : AEStronglyMeasurable _ _)
    rw [(measurePreserving_eval μ j).map_eq, show μ j = circularGaussian σ from rfl,
      integral_mul_conj_circularGaussian] at he
    exact he.symm
  · rw [ite_eq_right h]
    have hInd : iIndepFun (fun j (x : J → ℂ) ↦ x j) (Measure.pi μ) :=
      iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ measurable_id.aemeasurable)
    have hInd' : IndepFun (fun x : J → ℂ ↦ x j) (fun x : J → ℂ ↦ conj (x k)) (Measure.pi μ) :=
      (hInd.indepFun h).comp measurable_id Complex.continuous_conj.measurable
    rw [hInd'.integral_fun_mul_eq_mul_integral (measurable_pi_apply j).aestronglyMeasurable
      (Complex.continuous_conj.measurable.comp (measurable_pi_apply k)).aestronglyMeasurable,
      integral_circularGaussian_eval σ j, zero_mul]

/-- The Hermitian second moment of two complex linear forms of a Gaussian row. -/
theorem integral_gaussianRowAction_mul_conj (σ : ℝ≥0) (a b : J → ℂ) :
    (∫ x, gaussianRowAction a x * conj (gaussianRowAction b x)
      ∂(Measure.pi fun _ : J ↦ circularGaussian σ)) =
      ((2 * (σ : ℝ) : ℝ) : ℂ) * ∑ j, a j * conj (b j) := by
  classical
  let μ := Measure.pi fun _ : J ↦ circularGaussian σ
  let M (j k : J) (x : J → ℂ) := (a j * conj (b k)) * (x j * conj (x k))
  have hm (j k : J) : Integrable (M j k) μ :=
    (integrable_circularGaussian_eval_mul_conj σ j k).const_mul _
  have hx (x : J → ℂ) : gaussianRowAction a x * conj (gaussianRowAction b x) =
      ∑ j, ∑ k, M j k x := by
    simp only [gaussianRowAction, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [M, map_mul]
    ring
  change (∫ x, gaussianRowAction a x * conj (gaussianRowAction b x) ∂μ) = _
  simp_rw [hx, integral_finsetSum _ (fun j _ ↦ integrable_finsetSum _ (fun k _ ↦ hm j k))]
  calc
    _ = ∑ j, (a j * conj (b j)) * ((2 * (σ : ℝ) : ℝ) : ℂ) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_finsetSum _ (fun k _ ↦ hm j k)]
      unfold M
      simp_rw [integral_const_mul, μ, integral_circularGaussian_eval_mul_conj, mul_ite, mul_zero]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

/-- Coefficients of the orthogonal projection that removes one Gaussian constraint. -/
noncomputable def gaussianResidualCoefficients [DecidableEq J] (a : J → ℂ) (j l : J) : ℂ :=
  (if l = j then 1 else 0) - (conj (a j) / ((∑ k, ‖a k‖ ^ 2 : ℝ) : ℂ)) * a l

theorem gaussianRowResidual_eq_action [DecidableEq J] (a x : J → ℂ) (j : J) :
    gaussianRowResidual a x j = gaussianRowAction (gaussianResidualCoefficients a j) x := by
  unfold gaussianRowResidual gaussianRowLift gaussianRowAction gaussianResidualCoefficients
  simp only [Pi.sub_apply, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem sum_gaussianResidualCoefficients_mul_conj [DecidableEq J] (a : J → ℂ)
    (ha : 0 < ∑ l, ‖a l‖ ^ 2) (j k : J) :
    (∑ l, gaussianResidualCoefficients a j l * conj (gaussianResidualCoefficients a k l)) =
      (if j = k then 1 else 0) - conj (a j) * a k / ((∑ l, ‖a l‖ ^ 2 : ℝ) : ℂ) := by
  let A : ℂ := ((∑ l, ‖a l‖ ^ 2 : ℝ) : ℂ)
  let c (r : J) := conj (a r) / A
  let d (r l : J) : ℂ := if l = r then 1 else 0
  have hA : A ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hAc : conj A = A := Complex.conj_ofReal _
  have hdc (r l : J) : conj (d r l) = d r l := by unfold d; split <;> simp
  have hterm (l : J) : gaussianResidualCoefficients a j l *
      conj (gaussianResidualCoefficients a k l) =
        d j l * d k l - d j l * conj (c k * a l) - (c j * a l) * d k l +
          (c j * conj (c k)) * (a l * conj (a l)) := by
    change (d j l - c j * a l) * conj (d k l - c k * a l) = _
    rw [map_sub, hdc, map_mul]
    ring
  have hselect (r : J) (f : J → ℂ) : (∑ l, d r l * f l) = f r := by
    simp only [d, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hcross : (∑ l, (c j * a l) * d k l) = c j * a k := by
    simp_rw [mul_comm _ (d k _)]
    exact hselect k (fun l ↦ c j * a l)
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, hselect, hcross,
    ← Finset.mul_sum, sum_mul_conj_eq_norm_sq]
  change d k j - conj (c k * a j) - c j * a k + c j * conj (c k) * A =
    (if j = k then 1 else 0) - conj (a j) * a k / A
  dsimp only [d, c]
  rw [map_mul, map_div₀, hAc, Complex.conj_conj]
  field_simp [hA]
  ring

theorem integral_gaussianRowResidual (σ : ℝ≥0) (a : J → ℂ) (j : J) :
    (∫ x, gaussianRowResidual a x j ∂(Measure.pi fun _ : J ↦ circularGaussian σ)) = 0 := by
  classical
  simp_rw [gaussianRowResidual_eq_action, integral_gaussianRowAction]

/-- The conditional covariance of a Gaussian row is the original variance
times the orthogonal projection onto the kernel of its constraint. -/
theorem integral_gaussianRowResidual_mul_conj [DecidableEq J] (σ : ℝ≥0) (a : J → ℂ)
    (ha : 0 < ∑ l, ‖a l‖ ^ 2) (j k : J) :
    (∫ x, gaussianRowResidual a x j * conj (gaussianRowResidual a x k)
      ∂(Measure.pi fun _ : J ↦ circularGaussian σ)) =
      ((2 * (σ : ℝ) : ℝ) : ℂ) *
        ((if j = k then 1 else 0) - conj (a j) * a k / ((∑ l, ‖a l‖ ^ 2 : ℝ) : ℂ)) := by
  simp_rw [gaussianRowResidual_eq_action, integral_gaussianRowAction_mul_conj,
    sum_gaussianResidualCoefficients_mul_conj a ha]

theorem memLp_two_gaussianRowAffine (σ : ℝ≥0) (a : J → ℂ) (m : ℂ) :
    MemLp (fun x ↦ gaussianRowAction a x + m) 2 (Measure.pi fun _ : J ↦ circularGaussian σ) :=
  (memLp_two_gaussianRowAction σ a).add (memLp_const m)

theorem integrable_gaussianRowAffine_mul_conj (σ : ℝ≥0) (a b : J → ℂ) (m n : ℂ) :
    Integrable (fun x ↦ (gaussianRowAction a x + m) * conj (gaussianRowAction b x + n))
      (Measure.pi fun _ : J ↦ circularGaussian σ) :=
  (memLp_two_gaussianRowAffine σ a m).integrable_mul
    (memLp_two_conj_complex (memLp_two_gaussianRowAffine σ b n))

/-- The second moment of affine functions of one Gaussian row. -/
theorem integral_gaussianRowAffine_mul_conj (σ : ℝ≥0) (a b : J → ℂ) (m n : ℂ) :
    (∫ x, (gaussianRowAction a x + m) * conj (gaussianRowAction b x + n)
      ∂(Measure.pi fun _ : J ↦ circularGaussian σ)) =
      ((2 * (σ : ℝ) : ℝ) : ℂ) * (∑ j, a j * conj (b j)) + m * conj n := by
  let μ := Measure.pi fun _ : J ↦ circularGaussian σ
  have hA := memLp_two_gaussianRowAction σ a
  have hB := memLp_two_conj_complex (memLp_two_gaussianRowAction σ b)
  have h₁ : Integrable (fun x ↦ gaussianRowAction a x * conj (gaussianRowAction b x)) μ :=
    hA.integrable_mul hB
  have h₂ : Integrable (fun x ↦ gaussianRowAction a x * conj n) μ :=
    (hA.integrable (by norm_num)).mul_const _
  have h₃ : Integrable (fun x ↦ m * conj (gaussianRowAction b x)) μ :=
    (hB.integrable (by norm_num)).const_mul _
  have h₄ : Integrable (fun _ ↦ m * conj n) μ := integrable_const _
  have he (x : J → ℂ) : (gaussianRowAction a x + m) * conj (gaussianRowAction b x + n) =
      gaussianRowAction a x * conj (gaussianRowAction b x) + gaussianRowAction a x * conj n +
      m * conj (gaussianRowAction b x) + m * conj n := by
    rw [map_add]
    ring
  change (∫ x, _ ∂μ) = _
  simp_rw [he]
  have ha := integral_add ((h₁.add h₂).add h₃) h₄
  have hb := integral_add (h₁.add h₂) h₃
  simp only [Pi.add_apply] at ha hb
  rw [ha, hb, integral_add h₁ h₂]
  simp only [μ, integral_gaussianRowAction_mul_conj, integral_mul_const, integral_const_mul,
    integral_conj, integral_gaussianRowAction, map_zero, mul_zero, zero_mul, add_zero,
    integral_const, probReal_univ, one_smul]

end NHBandPoisson
