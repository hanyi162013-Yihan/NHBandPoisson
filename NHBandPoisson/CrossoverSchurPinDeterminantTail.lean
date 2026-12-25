module

public import NHBandPoisson.CrossoverSchurPinWick

/-! The squared determinant has a positive Wick sum. A wider circular
Gaussian gives an explicit tail estimate for the unbounded special
determinant, uniformly in the pin cutoff. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped NNReal ENNReal ComplexConjugate

namespace NHBandPoisson

local notation "P" => MvPolynomial (Fin 2) ℂ

def crossoverSchurPinAdjoint : P →+* P :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (starRingEnd ℂ)) (fun i : Fin 2 ↦ MvPolynomial.X i.rev)

theorem crossoverSchurPinPolynomialValue_adjoint (p : P) (u : ℂ) :
    crossoverSchurPinPolynomialValue (crossoverSchurPinAdjoint p) u = conj (crossoverSchurPinPolynomialValue p u) := by
  let ev := MvPolynomial.eval ![u,conj u]
  have h : ev.comp crossoverSchurPinAdjoint = (starRingEnd ℂ).comp ev := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [ev,crossoverSchurPinAdjoint]
    · intro i
      fin_cases i <;> simp [ev,crossoverSchurPinAdjoint, Fin.rev]
  exact DFunLike.congr_fun h p

def crossoverSchurPinSecondMoment (σ : ℝ≥0) (p : P) : ℝ :=
  (crossoverSchurPinWickSum σ (p * crossoverSchurPinAdjoint p)).re

theorem crossoverSchurPinPolynomialValue_normSq (p : P) (u : ℂ) :
    crossoverSchurPinPolynomialValue (p*crossoverSchurPinAdjoint p) u =
      (‖crossoverSchurPinPolynomialValue p u‖^2 : ℝ) := by
  rw [show crossoverSchurPinPolynomialValue (p*crossoverSchurPinAdjoint p) u =
    crossoverSchurPinPolynomialValue p u * crossoverSchurPinPolynomialValue (crossoverSchurPinAdjoint p) u from map_mul _ _ _,
    crossoverSchurPinPolynomialValue_adjoint,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem integrable_crossoverSchurPin_norm_sq (σ : ℝ≥0) (p : P) :
    Integrable (fun u ↦ ‖crossoverSchurPinPolynomialValue p u‖^2) (circularGaussian σ) := by
  have h := (integrable_crossoverSchurPinPolynomialValue σ (p*crossoverSchurPinAdjoint p)).re
  simpa only [RCLike.re_eq_complex_re,crossoverSchurPinPolynomialValue_normSq,Complex.ofReal_re] using h

theorem integral_crossoverSchurPin_norm_sq (σ : ℝ≥0) (p : P) :
    (∫ u, ‖crossoverSchurPinPolynomialValue p u‖^2 ∂circularGaussian σ) = crossoverSchurPinSecondMoment σ p := by
  have h := integral_crossoverSchurPinPolynomialValue σ (p*crossoverSchurPinAdjoint p)
  simp_rw [crossoverSchurPinPolynomialValue_normSq,integral_complex_ofReal] at h
  exact congrArg Complex.re h

/-- Dilation from variance σ to 2σ absorbs the large-pin event while
retaining the exact polynomial under the integral. -/
theorem circularGaussian_restrict_pinTail_le {σ : ℝ≥0} (hσ : 0 < σ) {R : ℝ} (hR : 0 ≤ R) :
    (circularGaussian σ).restrict {v | R ≤ ‖v‖} ≤
      ENNReal.ofReal (2*Real.exp (-R^2/(4*(σ:ℝ)))) • circularGaussian (2*σ) := by
  let D : Set ℂ := {v | R ≤ ‖v‖}
  have hD : MeasurableSet D := measurableSet_le measurable_const continuous_norm.measurable
  have hs : 0 < (σ:ℝ) := hσ
  have h₂ : 0 < 2*σ := by positivity
  let K := 2*Real.exp (-R^2/(4*(σ:ℝ)))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hcmp (v : ℂ) (hv : v ∈ D) :
      circularGaussianDensity σ v ≤ ENNReal.ofReal K * circularGaussianDensity (2*σ) v := by
    rw [circularGaussianDensity_eq_ofReal hσ, circularGaussianDensity_eq_ofReal h₂,← ENNReal.ofReal_mul hK]
    apply ENNReal.ofReal_le_ofReal
    unfold circularGaussianDensityReal
    push_cast
    have e : -‖v‖^2/(2*(σ:ℝ)) = -‖v‖^2/(4*(σ:ℝ)) + -‖v‖^2/(4*(σ:ℝ)) := by ring
    have hE := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (neg_le_neg (pow_le_pow_left₀ hR hv 2)) (by positivity : 0 ≤ 4*(σ:ℝ)))
    dsimp only [K]
    rw [e,Real.exp_add]
    have h₁ : (2*Real.pi*(σ:ℝ))⁻¹ = 2*(2*Real.pi*(2*(σ:ℝ)))⁻¹ := by field_simp [Real.pi_ne_zero]
    rw [h₁,show 2*(2*(σ:ℝ))=4*(σ:ℝ) by ring]
    nlinarith only [mul_le_mul_of_nonneg_right hE
      (by positivity : 0 ≤ (2*Real.pi*(2*(σ:ℝ)))⁻¹*Real.exp (-‖v‖^2/(4*(σ:ℝ))))]
  rw [circularGaussian_eq_withDensity hσ.ne', circularGaussian_eq_withDensity h₂.ne',
    restrict_withDensity hD, ← withDensity_indicator hD]
  change volume.withDensity (D.indicator _) ≤ ENNReal.ofReal K • volume.withDensity _
  rw [← withDensity_smul _ (measurable_circularGaussianDensity _)]
  apply withDensity_mono
  apply ae_of_all
  intro v
  by_cases hv : v ∈ D
  · simpa only [Set.indicator_of_mem hv,Pi.smul_apply,smul_eq_mul] using hcmp v hv
  · simp [hv]

theorem lintegral_crossoverSchurPin_normSq_tail_le {σ : ℝ≥0} (hσ : 0 < σ) {R : ℝ} (hR : 0 ≤ R) (p : P) :
    (∫⁻ u in {v : ℂ | R ≤ ‖v‖}, ENNReal.ofReal (‖crossoverSchurPinPolynomialValue p u‖^2) ∂circularGaussian σ) ≤
      ENNReal.ofReal (2*Real.exp (-R^2/(4*(σ:ℝ)))) * ENNReal.ofReal (crossoverSchurPinSecondMoment (2*σ) p) := by
  have h := lintegral_mono' (circularGaussian_restrict_pinTail_le hσ hR)
    (f := fun u ↦ ENNReal.ofReal (‖crossoverSchurPinPolynomialValue p u‖^2)) le_rfl
  rw [lintegral_smul_measure,← ofReal_integral_eq_lintegral_ofReal
    (integrable_crossoverSchurPin_norm_sq (2*σ) p) (ae_of_all _ fun u ↦ sq_nonneg _),
    integral_crossoverSchurPin_norm_sq] at h
  exact h

theorem integral_crossoverSchurPin_normSq_tail_le {σ : ℝ≥0} (hσ : 0 < σ) {R : ℝ} (hR : 0 ≤ R) (p : P) :
    (∫ u in {v : ℂ | R ≤ ‖v‖}, ‖crossoverSchurPinPolynomialValue p u‖^2 ∂circularGaussian σ) ≤
      (2*Real.exp (-R^2/(4*(σ:ℝ)))) * crossoverSchurPinSecondMoment (2*σ) p := by
  have h := lintegral_crossoverSchurPin_normSq_tail_le hσ hR p
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_crossoverSchurPin_norm_sq σ p).integrableOn
    (ae_of_all _ fun _ ↦ sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)] at h
  have hM : 0 ≤ crossoverSchurPinSecondMoment (2*σ) p := by
    rw [← integral_crossoverSchurPin_norm_sq]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

local notation "F" => Fin 2
local notation "M" => Matrix F F ℂ
local notation "J[" l "]" => Fin (l+1)
local notation "I[" l "]" => (J[l] × F)
local notation "T[" l "]" => Fin (2*l)

/-- Physical finite-width tail of the squared special determinant, in
microscopic upper-pin coordinates, with its exact Schur mass prefactor. -/
theorem exists_crossoverRankTwoSchurPin_special_normSq_tail {l : ℕ} {W : ℝ} (hW : 0 < W)
    (x : GinibreHermitianComponent 2 → RingIncrements (l+1)) :
    ∃ (p : ℝ) (a b : ℂ), 0 < p ∧ ∀ z w : ℂ, ∀ (ξ : F → ℂ) (A H : M)
      (Q : Matrix I[l] F ℂ) (U : Matrix I[l] T[l] ℂ) (X : J[l] → M) (Y : J[l] → ComplexUnitary F)
      (R : ℝ), 0 ≤ R →
      let d := a*w-b*z
      let E := fun u : ℂ ↦ crossoverSourcePositiveFiniteCost W !![z,u;0,w] x
      let P₀ := crossoverSchurPinSpecialPolynomial ξ (A-d • H) H Q U X Y
      (∫ u in {u : ℂ | R ≤ ‖u+d‖}, Real.exp (-E u) *
        ‖ginibreRingSpecialRadialFactor ξ (A+u • H) Q U X Y‖^2) ≤
          ((Real.pi/p)*Real.exp (-E (-d))) * (2*Real.exp (-p*R^2/2)) *
            crossoverSchurPinSecondMoment (Real.toNNReal p⁻¹) P₀ := by
  obtain ⟨p,a,b,hp,he⟩ := exists_crossoverSourcePositiveFiniteCost_rankTwo_gaussian hW x
  refine ⟨p,a,b,hp,?_⟩
  intro z w ξ A H Q U X Y R hR d E P₀
  let σ := Real.toNNReal ((2*p)⁻¹)
  let Z := (Real.pi/p)*Real.exp (-E (-d))
  let D := {u : ℂ | R ≤ ‖u+d‖}
  let C := {u : ℂ | R ≤ ‖u‖}
  let f (u : ℂ) := ‖ginibreRingSpecialRadialFactor ξ (A+u • H) Q U X Y‖^2
  let g (v : ℂ) := ‖crossoverSchurPinPolynomialValue P₀ v‖^2
  have hD : MeasurableSet D := measurableSet_le measurable_const (continuous_id.add continuous_const).norm.measurable
  have hC : MeasurableSet C := measurableSet_le measurable_const continuous_norm.measurable
  have hg (v : ℂ) : f (v-d) = g v := by
    dsimp [f,g,P₀]
    rw [crossoverSchurPinSpecialPolynomial_eval,sub_smul]
    congr 3
    abel
  have hL (u : ℂ) : Real.exp (-E u) • ((D.indicator f u : ℝ):ℂ) =
      ((D.indicator (fun t ↦ Real.exp (-E t)*f t) u : ℝ):ℂ) := by
    by_cases hu : u ∈ D <;> simp [hu,Complex.real_smul]
  have hRhs (v : ℂ) : D.indicator f (v-d) = C.indicator g v := by
    have hv : v-d ∈ D ↔ v ∈ C := by simp [D,C]
    by_cases h : v ∈ C
    · rw [indicator_of_mem (hv.mpr h),indicator_of_mem h,hg]
    · rw [indicator_of_notMem (mt hv.mp h),indicator_of_notMem h]
  have hEq := (he z w).2 (fun u ↦ ((D.indicator f u : ℝ):ℂ))
  change (∫ u : ℂ, Real.exp (-E u) • ((D.indicator f u : ℝ):ℂ)) =
    Z • ∫ v, ((D.indicator f (v-d) : ℝ):ℂ) ∂circularGaussian σ at hEq
  simp_rw [hL,hRhs,integral_complex_ofReal,integral_indicator hD,integral_indicator hC,
    Complex.real_smul,← Complex.ofReal_mul] at hEq
  have h := Complex.ofReal_injective hEq
  have hs : 0 < σ := Real.toNNReal_pos.mpr (by positivity)
  have hσ : (σ:ℝ) = (2*p)⁻¹ := Real.coe_toNNReal _ (by positivity)
  have ht : 2*σ = Real.toNNReal p⁻¹ := by
    ext
    rw [NNReal.coe_mul,NNReal.coe_ofNat,hσ,Real.coe_toNNReal _ (by positivity)]
    field_simp
  have hTail := integral_crossoverSchurPin_normSq_tail_le hs hR P₀
  rw [hσ,ht,show -R^2/(4*(2*p)⁻¹) = -p*R^2/2 by field_simp; ring] at hTail
  change (∫ u in D, Real.exp (-E u)*f u) ≤ (Z*_) * _
  rw [h]
  have hZ : 0 ≤ Z := mul_nonneg (div_nonneg Real.pi_pos.le hp.le) (Real.exp_nonneg _)
  calc
    Z * (∫ u in C, g u ∂circularGaussian σ) ≤ Z * ((2*Real.exp (-p*R^2/2)) * _) :=
      mul_le_mul_of_nonneg_left hTail hZ
    _ = _ := (mul_assoc _ _ _).symm

end NHBandPoisson
