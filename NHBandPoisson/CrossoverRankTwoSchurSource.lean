module

public import NHBandPoisson.CrossoverSourcePositiveStateCost
public import NHBandPoisson.CircularGaussianAffineLaplace

/-! The positive source of an upper triangular two-point Schur pin is a
scalar Gaussian cost in the off-diagonal pin, for each positive frame path. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ComplexOrder ComplexConjugate NNReal ENNReal

namespace NHBandPoisson

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
local notation "X" => C(unitInterval, Fin 2 → ℝ) × C(unitInterval, Fin 2 → Fin 2 → ℂ)

theorem crossoverSourcePositiveMassTrace_rankTwo (G : M) (hG : G.PosDef) (z w u : ℂ) :
    crossoverSourcePositiveMassTrace !![z,u;0,w] (G,G) =
      ((Complex.normSq z + Complex.normSq w +
        Complex.normSq (G 0 0 * u + G 0 1 * (w-z)) / G.det.re : ℝ) : ℂ) := by
  have hD := Complex.pos_iff.mp hG.det_pos
  have hReal : (G.det.re : ℂ) = G.det := by
    apply Complex.ext <;> simp [hD.2]
  have h₀₀ : conj (G 0 0) = G 0 0 := hG.isHermitian.apply 0 0
  have h₁₀ : conj (G 0 1) = G 1 0 := hG.isHermitian.apply 1 0
  simp only [Complex.ofReal_add, Complex.ofReal_div, hReal, Complex.normSq_eq_conj_mul_self,
    map_add, map_mul, map_sub, h₀₀, h₁₀]
  unfold crossoverSourcePositiveMassTrace
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two]
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    smul_eq_mul, div_eq_mul_inv]
  field_simp [hG.det_pos.ne']
  rw [Matrix.det_fin_two]
  ring

private def timeMean : C(unitInterval, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ s in (0:ℝ)..1, f (projIcc 0 1 zero_le_one s)
  map_add' f g := intervalIntegral.integral_add
    ((f.continuous.comp continuous_projIcc).intervalIntegrable _ _)
    ((g.continuous.comp continuous_projIcc).intervalIntegrable _ _)
  map_smul' r f := by
    change (∫ s in (0:ℝ)..1, r * f (projIcc 0 1 zero_le_one s)) = _
    rw [intervalIntegral.integral_const_mul]
    rfl

private theorem timeMean_const (r : ℝ) : timeMean (ContinuousMap.const _ r) = r := by
  change (∫ _ in (0:ℝ)..1, r) = r
  simp

private theorem normSq_affine_expand (a b u v : ℂ) :
    Complex.normSq (a*u + b*v) = Complex.normSq a * Complex.normSq u +
      (conj a*b).re * (2*(conj u*v).re) - (conj a*b).im * (2*(conj u*v).im) +
      Complex.normSq b * Complex.normSq v := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem sourceCost_eq_timeMean (T : M) (x : X) :
    crossoverSourcePositiveContinuumCost T x =
      timeMean ⟨fun t ↦ (crossoverSourcePositiveStateTrace T x t).re,
        Complex.continuous_re.comp (crossoverSourcePositiveStateTrace T x).continuous⟩ := by
  let f := crossoverSourcePositiveStateTrace T x
  change Complex.reCLM (∫ s in (0:ℝ)..1, f (projIcc 0 1 zero_le_one s)) = _
  have hi : IntervalIntegrable (fun s : ℝ ↦ f (projIcc 0 1 zero_le_one s)) volume 0 1 :=
    (f.continuous.comp continuous_projIcc).intervalIntegrable _ _
  exact (Complex.reCLM.intervalIntegral_comp_comm hi).symm

theorem crossoverSourcePositiveContinuumCost_rankTwo_lower (x : X) (z w u : ℂ) :
    Complex.normSq z + Complex.normSq w ≤
      crossoverSourcePositiveContinuumCost !![z,u;0,w] x := by
  rw [sourceCost_eq_timeMean, ← timeMean_const (Complex.normSq z + Complex.normSq w)]
  apply intervalIntegral.integral_mono_on zero_le_one (continuous_const.intervalIntegrable _ _)
    ((Complex.continuous_re.comp ((crossoverSourcePositiveStateTrace _ x).continuous.comp
      continuous_projIcc)).intervalIntegrable _ _)
  intro s _
  let t := projIcc (0:ℝ) 1 zero_le_one s
  let G := crossoverSourcePositiveStateGram x t
  change _ ≤ (crossoverSourcePositiveMassTrace _ (G,G)).re
  rw [crossoverSourcePositiveMassTrace_rankTwo G (crossoverSourcePositiveStateGram_posDef x t)]
  simp only [Complex.ofReal_re]
  exact le_add_of_nonneg_right (div_nonneg (Complex.normSq_nonneg _)
    (Complex.pos_iff.mp (crossoverSourcePositiveStateGram_posDef x t).det_pos).1.le)

/-- For a fixed normalized frame, three coefficients determine the source
cost simultaneously at every pair of eigenvalues and every upper pin. -/
theorem exists_crossoverSourcePositiveContinuumCost_rankTwo_coefficients (x : X) :
    ∃ (A : ℝ) (B : ℂ) (C : ℝ), 0 < A ∧ ∀ z w u : ℂ,
      crossoverSourcePositiveContinuumCost !![z,u;0,w] x =
        Complex.normSq z + Complex.normSq w + A * Complex.normSq u +
        B.re * (2*(conj u*(w-z)).re) - B.im * (2*(conj u*(w-z)).im) +
        C * Complex.normSq (w-z) := by
  let F := crossoverSourcePositiveStateGram x
  let a : C(unitInterval,ℂ) := ⟨fun t ↦ F t 0 0, by fun_prop⟩
  let b : C(unitInterval,ℂ) := ⟨fun t ↦ F t 0 1, by fun_prop⟩
  let D : C(unitInterval,ℝ) := ⟨fun t ↦ (F t).det.re, by fun_prop⟩
  have hD (t) : 0 < D t := (Complex.pos_iff.mp (crossoverSourcePositiveStateGram_posDef x t).det_pos).1
  let P : C(unitInterval,ℝ) := ⟨fun t ↦ Complex.normSq (a t) / D t,
    (Complex.continuous_normSq.comp a.continuous).div D.continuous fun t ↦ (hD t).ne'⟩
  let Q : C(unitInterval,ℝ) := ⟨fun t ↦ Complex.normSq (b t) / D t,
    (Complex.continuous_normSq.comp b.continuous).div D.continuous fun t ↦ (hD t).ne'⟩
  let K : C(unitInterval,ℂ) := ⟨fun t ↦ conj (a t) * b t, by fun_prop⟩
  let U : C(unitInterval,ℝ) := ⟨fun t ↦ (K t).re / D t,
    (Complex.continuous_re.comp K.continuous).div D.continuous fun t ↦ (hD t).ne'⟩
  let V : C(unitInterval,ℝ) := ⟨fun t ↦ (K t).im / D t,
    (Complex.continuous_im.comp K.continuous).div D.continuous fun t ↦ (hD t).ne'⟩
  have hP (t) : 0 < P t := div_pos (Complex.normSq_pos.mpr
    ((crossoverSourcePositiveStateGram_posDef x t).diag_pos (i := 0)).ne') (hD t)
  refine ⟨timeMean P, ⟨timeMean U, timeMean V⟩, timeMean Q, ?_, ?_⟩
  · apply intervalIntegral.integral_pos zero_lt_one (P.continuous.comp continuous_projIcc).continuousOn
      (fun s _ ↦ (hP _).le)
    exact ⟨0, ⟨le_rfl,zero_le_one⟩, hP _⟩
  intro z w u
  let f := crossoverSourcePositiveStateTrace !![z,u;0,w] x
  let g : C(unitInterval,ℝ) := ⟨fun t ↦ (f t).re, Complex.continuous_re.comp f.continuous⟩
  have e : g = ContinuousMap.const _ (Complex.normSq z + Complex.normSq w) +
      Complex.normSq u • P + (2*(conj u*(w-z)).re) • U -
      (2*(conj u*(w-z)).im) • V + Complex.normSq (w-z) • Q := by
    ext t
    change (crossoverSourcePositiveMassTrace _ (F t,F t)).re = _
    rw [crossoverSourcePositiveMassTrace_rankTwo (F t) (crossoverSourcePositiveStateGram_posDef x t)]
    change _ + _ + Complex.normSq (a t*u + b t*(w-z)) / D t = _
    rw [normSq_affine_expand]
    simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      ContinuousMap.const_apply, smul_eq_mul]
    change _ = _ + _ + _ * ((conj (a t)*b t).re / D t) -
      _ * ((conj (a t)*b t).im / D t) + _ * (Complex.normSq (b t) / D t)
    dsimp only [P, ContinuousMap.coe_mk]
    ring
  rw [sourceCost_eq_timeMean]
  change timeMean g = _
  rw [e]
  simp only [map_add, map_sub, map_smul, timeMean_const, smul_eq_mul]
  ring

/-- The complex upper pin is integrated against planar Lebesgue measure.
The center, precision and residual depend only on the mean-normalized path. -/
theorem exists_integral_crossoverSourcePositiveContinuumWeight_rankTwo (x : X) :
    ∃ (A : ℝ) (m : ℂ) (V : ℝ), 0 < A ∧ 0 ≤ V ∧
      (∀ z w u : ℂ, crossoverSourcePositiveContinuumCost !![z,u;0,w] x =
        Complex.normSq z + Complex.normSq w + V * Complex.normSq (w-z) +
        A * Complex.normSq (u + m*(w-z))) ∧
      ∀ z w : ℂ, (∫ u : ℂ, Real.exp (-crossoverSourcePositiveContinuumCost !![z,u;0,w] x)) =
        (Real.pi / A) * Real.exp (-(Complex.normSq z + Complex.normSq w + V * Complex.normSq (w-z))) := by
  obtain ⟨A,B,C,hA,hcost⟩ := exists_crossoverSourcePositiveContinuumCost_rankTwo_coefficients x
  let m := B / (A : ℂ)
  let V := C - A * Complex.normSq m
  have hAc : (A:ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hB : B = (A:ℂ)*m := by dsimp [m]; field_simp
  have hSquare (z w u : ℂ) : crossoverSourcePositiveContinuumCost !![z,u;0,w] x =
      Complex.normSq z + Complex.normSq w + V * Complex.normSq (w-z) +
        A * Complex.normSq (u+m*(w-z)) := by
    have he := normSq_affine_expand 1 m u (w-z)
    simp only [map_one, one_mul] at he
    rw [hcost, he]
    nth_rw 1 [hB]
    nth_rw 1 [hB]
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    unfold V
    ring
  have hV := crossoverSourcePositiveContinuumCost_rankTwo_lower x 0 1 (-m)
  rw [hSquare] at hV
  simp only [map_zero, map_one, sub_zero, mul_one, neg_add_cancel, mul_zero,
    add_zero, zero_add] at hV
  refine ⟨A,m,V,hA,by linarith,hSquare,?_⟩
  intro z w
  let c := Complex.normSq z + Complex.normSq w + V * Complex.normSq (w-z)
  let f (v : ℂ) := Real.exp (-(A * ‖v‖^2))
  have hFactor (u : ℂ) : Real.exp (-crossoverSourcePositiveContinuumCost !![z,u;0,w] x) =
      Real.exp (-c) * f (u + m*(w-z)) := by
    rw [hSquare, neg_add, Real.exp_add, Complex.normSq_eq_norm_sq (u + m*(w-z))]
  simp_rw [hFactor, integral_const_mul, integral_add_right_eq_self (f := f)]
  rw [show (∫ v, f v) = Real.pi / A from integral_complex_exp_neg_mul_norm_sq hA]
  exact mul_comm _ _

/-- Gaussian elimination of a planar Schur pin while retaining an arbitrary
complex test of that pin. -/
theorem integral_schurPin_gaussian_of_square {A : ℝ} (hA : 0 < A)
    (c : ℝ) (d : ℂ) (E : ℂ → ℝ) (hE : ∀ u, E u = c + A * Complex.normSq (u+d))
    (f : ℂ → ℂ) :
    (∫ u : ℂ, Real.exp (-E u) • f u) =
      ((Real.pi/A) * Real.exp (-c)) •
        ∫ v, f (v-d) ∂circularGaussian ⟨(2*A)⁻¹, by positivity⟩ := by
  let σ : ℝ≥0 := ⟨(2*A)⁻¹, by positivity⟩
  have hσ : 0 < σ := by change 0 < (2*A)⁻¹; positivity
  have hDensity (v : ℂ) : (circularGaussianDensity σ v).toReal =
      (A/Real.pi) * Real.exp (-(A*‖v‖^2)) := by
    rw [circularGaussianDensity_eq_ofReal hσ, ENNReal.toReal_ofReal (circularGaussianDensityReal_nonneg _ _)]
    change (2*Real.pi*(2*A)⁻¹)⁻¹ * Real.exp (-‖v‖^2/(2*(2*A)⁻¹)) = _
    have he : 2*(2*A)⁻¹ = A⁻¹ := by field_simp
    rw [show 2*Real.pi*(2*A)⁻¹ = Real.pi*(2*(2*A)⁻¹) by ring, he, mul_inv, inv_inv, div_inv_eq_mul]
    ring_nf
  let e := Real.exp (-c)
  let g (v : ℂ) := Real.exp (-(A*‖v‖^2)) • f (v-d)
  have hL (u : ℂ) : Real.exp (-E u) • f u =
      e • g (u+d) := by
    rw [hE, neg_add, Real.exp_add, Complex.normSq_eq_norm_sq (u+d), mul_smul]
    simp [e, g]
  have hR (v : ℂ) : (circularGaussianDensity σ v).toReal • f (v-d) = (A/Real.pi) • g v := by
    rw [hDensity, mul_smul]
  simp_rw [hL, integral_smul, integral_add_right_eq_self (f := g)]
  rw [circularGaussian_eq_withDensity hσ.ne',
    integral_withDensity_eq_integral_toReal_smul (measurable_circularGaussianDensity _) (ae_of_all _ fun v ↦ by
      rw [circularGaussianDensity_eq_ofReal hσ]
      exact ENNReal.ofReal_lt_top)]
  change e • (∫ v, g v) = ((Real.pi/A)*e) • ∫ v, (circularGaussianDensity σ v).toReal • f (v-d)
  simp_rw [hR, integral_smul, smul_smul]
  congr 1
  field_simp [Real.pi_ne_zero]

/-- The same elimination retains a pin-dependent observable, such as a
determinant. Under the normalized positive source its pin has a translated
circular Gaussian law for every pair of marks. -/
theorem exists_crossoverRankTwoSchurSource_gaussianIntegral (x : X) :
    ∃ (σ : ℝ≥0) (m : ℂ), 0 < σ ∧ ∀ (z w : ℂ) (f : ℂ → ℂ),
      (∫ u : ℂ, Real.exp (-crossoverSourcePositiveContinuumCost !![z,u;0,w] x) • f u) =
        (∫ u : ℂ, Real.exp (-crossoverSourcePositiveContinuumCost !![z,u;0,w] x)) •
        ∫ v, f (v - m*(w-z)) ∂circularGaussian σ := by
  obtain ⟨A,m,V,hA,_,hSquare,hMass⟩ := exists_integral_crossoverSourcePositiveContinuumWeight_rankTwo x
  refine ⟨⟨(2*A)⁻¹, by positivity⟩,m,?_,?_⟩
  · change 0 < (2*A)⁻¹
    positivity
  intro z w f
  rw [hMass]
  exact integral_schurPin_gaussian_of_square hA _ _ _ (hSquare z w) f

end NHBandPoisson
