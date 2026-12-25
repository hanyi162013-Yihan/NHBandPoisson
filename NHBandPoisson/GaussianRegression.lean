module

public import NHBandPoisson.CircularGaussian
public import Mathlib.Probability.Independence.CharacteristicFunction

/-! Gaussian regression for a complex linear combination of independent circular Gaussians. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Complex
open scoped BigOperators NNReal ComplexConjugate RealInnerProductSpace

namespace NHBandPoisson

variable {J : Type*} [Fintype J]

/-- The complex linear constraint being conditioned on. -/
noncomputable def gaussianRowAction (a x : J → ℂ) : ℂ := ∑ j, a j * x j

/-- The row of minimum squared norm with the prescribed action. -/
noncomputable def gaussianRowLift (a : J → ℂ) (u : ℂ) : J → ℂ :=
  fun j ↦ (conj (a j) / ((∑ k, ‖a k‖ ^ 2 : ℝ) : ℂ)) * u

/-- The part of a row left after subtracting the regression on its action. -/
noncomputable def gaussianRowResidual (a x : J → ℂ) : J → ℂ :=
  x - gaussianRowLift a (gaussianRowAction a x)

theorem continuous_gaussianRowAction (a : J → ℂ) : Continuous (gaussianRowAction a) := by
  unfold gaussianRowAction
  fun_prop

theorem continuous_gaussianRowResidual (a : J → ℂ) : Continuous (gaussianRowResidual a) := by
  unfold gaussianRowResidual gaussianRowLift gaussianRowAction
  fun_prop

/-- The joint characteristic function of a circular Gaussian product evaluated
against any real part of a complex linear form. -/
theorem integral_exp_re_gaussianRowAction (σ : ℝ≥0) (a : J → ℂ) :
    (∫ x, Complex.exp (((gaussianRowAction a x).re : ℂ) * I)
      ∂(Measure.pi fun _ : J ↦ circularGaussian σ)) =
        Complex.exp ((-(σ : ℝ) * (∑ j, ‖a j‖ ^ 2) / 2 : ℝ) : ℂ) := by
  let μ := Measure.pi fun _ : J ↦ circularGaussian σ
  have he : (∫ x, Complex.exp (((gaussianRowAction a x).re : ℂ) * I) ∂μ) =
      charFun (μ.map (gaussianRowAction a)) (1 : ℂ) := by
    rw [charFun_apply, integral_map (continuous_gaussianRowAction a).measurable.aemeasurable
      (by fun_prop : AEStronglyMeasurable _ _)]
    simp only [Complex.inner, one_mul]
    have h : ∀ z : ℂ, (conj z).re = z.re := Complex.conj_re
    simp only [h]
  rw [he]
  unfold μ gaussianRowAction
  rw [circularGaussian_weighted_sum, charFun_circularGaussian, norm_one, one_pow, mul_one]
  congr 2
  simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm, ← Finset.mul_sum]
  ring

private theorem complex_dual_eq_re (L : StrongDual ℝ ℂ) (x : ℂ) :
    L x = ((((L 1 : ℝ) : ℂ) - ((L I : ℝ) : ℂ) * I) * x).re := by
  have hx : x = x.re • (1 : ℂ) + x.im • I := by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  conv_lhs => rw [hx]
  simp only [map_add, map_smul, smul_eq_mul, Complex.mul_re, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im]
  ring

private theorem pi_dual_eq_re (L : StrongDual ℝ (J → ℂ)) :
    ∃ b : J → ℂ, ∀ x, L x = (gaussianRowAction b x).re := by
  classical
  let b (j : J) : ℂ := (L (Pi.single j 1) : ℂ) - (L (Pi.single j I) : ℂ) * I
  refine ⟨b, fun x ↦ ?_⟩
  have hx : (∑ j, Pi.single j (x j)) = x := Finset.univ_sum_single x
  conv_lhs => rw [← hx, map_sum]
  unfold gaussianRowAction
  -- Expand each term in the real basis 1, I for the complex coordinate.
  change (∑ j, L (Pi.single j (x j))) = (Complex.reCLM (∑ j, b j * x j))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  let M : StrongDual ℝ ℂ := L.comp (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : J ↦ ℂ) j)
  exact complex_dual_eq_re M (x j)

/-- A transformation preserves a homogeneous circular Gaussian product if
each complex linear form is taken to a form of the same squared norm. -/
theorem map_circularGaussian_pi_eq_of_preserves_forms {I : Type*} [Fintype I]
    (σ : ℝ≥0) (T : (I → ℂ) → (J → ℂ))
    (hT : Measurable T)
    (h : ∀ a : J → ℂ, ∃ b : I → ℂ, (∀ x, gaussianRowAction a (T x) = gaussianRowAction b x) ∧
      (∑ j, ‖b j‖ ^ 2) = ∑ j, ‖a j‖ ^ 2) :
    (Measure.pi fun _ : I ↦ circularGaussian σ).map T =
      Measure.pi fun _ : J ↦ circularGaussian σ := by
  apply Measure.ext_of_charFunDual
  funext L
  obtain ⟨a, ha⟩ := pi_dual_eq_re L
  obtain ⟨b, hb, hnorm⟩ := h a
  let μ := Measure.pi fun _ : I ↦ circularGaussian σ
  let ν := Measure.pi fun _ : J ↦ circularGaussian σ
  change charFunDual (μ.map T) L = charFunDual ν L
  rw [charFunDual_apply, charFunDual_apply, integral_map hT.aemeasurable
    (by fun_prop : AEStronglyMeasurable _ _)]
  simp_rw [ha, hb, μ, ν, integral_exp_re_gaussianRowAction, hnorm]

private theorem sum_norm_sq_add_of_orthogonal (r s : J → ℂ)
    (h : ∑ j, r j * conj (s j) = 0) :
    (∑ j, ‖r j + s j‖ ^ 2) = (∑ j, ‖r j‖ ^ 2) + (∑ j, ‖s j‖ ^ 2) := by
  have hre : (∑ j, (r j * conj (s j)).re) = 0 := by
    change (∑ j, Complex.reCLM (r j * conj (s j))) = 0
    rw [← map_sum, h, map_zero]
  simp only [Complex.sq_norm, Complex.normSq_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hre]
  ring

theorem sum_mul_conj_eq_norm_sq (a : J → ℂ) :
    (∑ j, a j * conj (a j)) = ((∑ j, ‖a j‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  simp only [Complex.mul_conj, Complex.sq_norm]

private theorem action_residual_dual_parts (a b : J → ℂ) (c : ℂ)
    (ha : 0 < ∑ j, ‖a j‖ ^ 2) :
    ∃ r s : J → ℂ, (∀ x, c * gaussianRowAction a x = gaussianRowAction s x) ∧
      (∀ x, gaussianRowAction b (gaussianRowResidual a x) = gaussianRowAction r x) ∧
      (∑ j, r j * conj (s j)) = 0 := by
  let A : ℂ := ((∑ j, ‖a j‖ ^ 2 : ℝ) : ℂ)
  let K : ℂ := (∑ j, b j * conj (a j)) / A
  let r (j : J) := b j - K * a j
  let s (j : J) := c * a j
  have hA : A ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  refine ⟨r, s, ?_, ?_, ?_⟩
  · intro x
    unfold gaussianRowAction s
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · intro x
    have hterm (j : J) : b j * gaussianRowResidual a x j =
        b j * x j - (b j * conj (a j) / A) * gaussianRowAction a x := by
      unfold gaussianRowResidual gaussianRowLift
      change b j * (x j - (conj (a j) / A) * gaussianRowAction a x) = _
      ring
    unfold gaussianRowAction at hterm
    unfold gaussianRowAction
    simp only [hterm, r, sub_mul, mul_assoc, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div, K]
  · have hterm (j : J) : r j * conj (s j) =
        conj c * (b j * conj (a j) - K * (a j * conj (a j))) := by
      simp only [r, s, map_mul]
      ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_mul_conj_eq_norm_sq]
    change conj c * ((∑ j, b j * conj (a j)) - K * A) = 0
    dsimp only [K]
    rw [div_mul_cancel₀ _ hA, sub_self, mul_zero]

omit [Fintype J] in
private theorem charFunDual_map_eq_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure (J → ℂ)} {f : (J → ℂ) → E}
    (hf : Measurable f) (L : StrongDual ℝ E) :
    charFunDual (μ.map f) L = ∫ x, Complex.exp (((L (f x) : ℝ) : ℂ) * I) ∂μ := by
  rw [charFunDual_apply, integral_map hf.aemeasurable
    (by fun_prop : AEStronglyMeasurable _ _)]

/-- The row residual is independent of its complex linear constraint. -/
theorem indepFun_gaussianRowAction_residual (σ : ℝ≥0) (a : J → ℂ)
    (ha : 0 < ∑ j, ‖a j‖ ^ 2) :
    IndepFun (gaussianRowAction a) (gaussianRowResidual a)
      (Measure.pi fun _ : J ↦ circularGaussian σ) := by
  let μ := Measure.pi fun _ : J ↦ circularGaussian σ
  have hS := (continuous_gaussianRowAction a).measurable
  have hR := (continuous_gaussianRowResidual a).measurable
  rw [indepFun_iff_charFunDual_prod hS.aemeasurable hR.aemeasurable]
  intro L
  let L₁ : StrongDual ℝ ℂ := L.comp (ContinuousLinearMap.inl ℝ ℂ (J → ℂ))
  let L₂ : StrongDual ℝ (J → ℂ) := L.comp (ContinuousLinearMap.inr ℝ ℂ (J → ℂ))
  let c : ℂ := (L₁ 1 : ℂ) - (L₁ I : ℂ) * I
  obtain ⟨b, hb⟩ := pi_dual_eq_re L₂
  obtain ⟨r, s, hs, hr, hrs⟩ := action_residual_dual_parts a b c ha
  have hleft (x : J → ℂ) : L₁ (gaussianRowAction a x) = (gaussianRowAction s x).re := by
    rw [← hs]
    exact complex_dual_eq_re L₁ _
  have hright (x : J → ℂ) : L₂ (gaussianRowResidual a x) = (gaussianRowAction r x).re := by
    rw [hb, hr]
  have hpair (x : J → ℂ) :
      L (gaussianRowAction a x, gaussianRowResidual a x) =
        (gaussianRowAction (fun j ↦ r j + s j) x).re := by
    have hadd : L (gaussianRowAction a x, gaussianRowResidual a x) =
        L₁ (gaussianRowAction a x) + L₂ (gaussianRowResidual a x) := by
      unfold L₁ L₂
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add]
      congr 1
      simp
    rw [hadd, hleft, hright]
    unfold gaussianRowAction
    simp only [add_mul, Finset.sum_add_distrib, Complex.add_re]
    ring
  change charFunDual (μ.map (fun x ↦ (gaussianRowAction a x, gaussianRowResidual a x))) L =
    charFunDual (μ.map (gaussianRowAction a)) L₁ * charFunDual (μ.map (gaussianRowResidual a)) L₂
  rw [charFunDual_map_eq_integral (hS.prodMk hR), charFunDual_map_eq_integral hS,
    charFunDual_map_eq_integral hR]
  simp_rw [hpair, hleft, hright, μ, integral_exp_re_gaussianRowAction, ← Complex.exp_add]
  apply congrArg Complex.exp
  rw [← Complex.ofReal_add, sum_norm_sq_add_of_orthogonal r s hrs]
  congr 1
  ring

theorem continuous_gaussianRowLift (a : J → ℂ) : Continuous (gaussianRowLift a) := by
  unfold gaussianRowLift
  fun_prop

theorem gaussianRowAction_add (a x y : J → ℂ) :
    gaussianRowAction a (x + y) = gaussianRowAction a x + gaussianRowAction a y := by
  simp only [gaussianRowAction, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem gaussianRowAction_sub (a x y : J → ℂ) :
    gaussianRowAction a (x - y) = gaussianRowAction a x - gaussianRowAction a y := by
  simp only [gaussianRowAction, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem gaussianRowAction_lift (a : J → ℂ) (u : ℂ) (ha : 0 < ∑ j, ‖a j‖ ^ 2) :
    gaussianRowAction a (gaussianRowLift a u) = u := by
  let A : ℂ := ((∑ j, ‖a j‖ ^ 2 : ℝ) : ℂ)
  have hA : A ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  change (∑ j, a j * (conj (a j) / A * u)) = u
  simp only [← mul_assoc, ← mul_div_assoc, ← Finset.sum_mul, ← Finset.sum_div,
    sum_mul_conj_eq_norm_sq]
  change A / A * u = u
  rw [div_self hA, one_mul]

theorem gaussianRowAction_residual (a x : J → ℂ) (ha : 0 < ∑ j, ‖a j‖ ^ 2) :
    gaussianRowAction a (gaussianRowResidual a x) = 0 := by
  rw [gaussianRowResidual, gaussianRowAction_sub, gaussianRowAction_lift a _ ha, sub_self]

theorem gaussianRowResidual_add_lift (a x : J → ℂ) :
    gaussianRowResidual a x + gaussianRowLift a (gaussianRowAction a x) = x :=
  sub_add_cancel _ _

end NHBandPoisson
