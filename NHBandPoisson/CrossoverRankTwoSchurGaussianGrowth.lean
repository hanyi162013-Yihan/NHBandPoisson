module

public import NHBandPoisson.CrossoverRankTwoSchurSource

/-! The completed-square rank-two Schur source integrates observables
with exponential growth in the absolute value of the upper pin. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Filter
open scoped ComplexOrder NNReal

namespace NHBandPoisson

theorem integrable_schurPin_gaussian_of_exp_growth {A K b : ℝ} (hA : 0<A)
    (hK : 0≤K) (hb : 0≤b) (c : ℝ) (d : ℂ) (f : ℂ→ℂ)
    (hf : Measurable f) (h : ∀ u,‖f u‖≤K*Real.exp (b*‖u‖)) :
    Integrable (fun u ↦ Real.exp (-(c+A*Complex.normSq (u+d))) • f u) := by
  let H (u : ℂ) := Real.exp (-(A/2)*‖u+d‖^2)
  have hH : Integrable H := by
    by_contra! hI
    have hZero := integral_undef hI
    have hEval : (∫ u,H u)=Real.pi/(A/2) := by
      let g (v : ℂ) := Real.exp (-(A/2)*‖v‖^2)
      change (∫ u,g (u+d))=_
      rw [integral_add_right_eq_self (f:=g)]
      simpa only [g,neg_mul] using integral_complex_exp_neg_mul_norm_sq (half_pos hA)
    exact (div_pos Real.pi_pos (half_pos hA)).ne' (hEval.symm.trans hZero)
  let B := -c+b*‖d‖+b^2/(2*A)
  have hExp : Continuous (fun u : ℂ ↦ Real.exp (-(c+A*Complex.normSq (u+d)))) := by fun_prop
  have hMeas := hExp.measurable.smul hf
  refine (hH.const_mul (K*Real.exp B)).mono' hMeas.aestronglyMeasurable
    (Eventually.of_forall fun u ↦ ?_)
  have hTriangle : ‖u‖≤‖u+d‖+‖d‖ := by
    simpa only [add_sub_cancel_right,norm_neg,← sub_eq_add_neg] using norm_sub_le (u+d) d
  have hYoung : b*‖u+d‖≤(A/2)*‖u+d‖^2+b^2/(2*A) := by
    have hQ : (b*‖u+d‖-(A/2)*‖u+d‖^2)*(2*A)≤b^2 := by
      nlinarith only [sq_nonneg (A*‖u+d‖-b)]
    have h := (le_div_iff₀ (show 0<2*A by positivity)).mpr hQ
    linarith only [h]
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,Complex.normSq_eq_norm_sq]
  calc
    _ ≤ Real.exp (-(c+A*‖u+d‖^2))*(K*Real.exp (b*‖u‖)) :=
      mul_le_mul_of_nonneg_left (h u) (Real.exp_pos _).le
    _ = K*Real.exp (-(c+A*‖u+d‖^2)+b*‖u‖) := by rw [Real.exp_add]; ring
    _ ≤ K*Real.exp (B+(-(A/2)*‖u+d‖^2)) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK
      unfold B
      have hNorm := mul_le_mul_of_nonneg_left hTriangle hb
      linarith only [hNorm,hYoung]
    _ = _ := by unfold H; rw [Real.exp_add]; ring

theorem exists_crossoverRankTwoSchurSource_integrable_gaussian_observable
    (x : C(unitInterval, Fin 2 → ℝ) × C(unitInterval, Fin 2 → Fin 2 → ℂ)) :
    ∃ (σ : ℝ≥0) (m : ℂ), 0<σ ∧ ∀ (z w : ℂ) (f : ℂ→ℂ) (K b : ℝ),
      0≤K → 0≤b → Measurable f → (∀ u,‖f u‖≤K*Real.exp (b*‖u‖)) →
      Integrable (fun u : ℂ ↦ Real.exp (-crossoverSourcePositiveContinuumCost !![z,u;0,w] x) • f u) ∧
      (∫ u : ℂ,Real.exp (-crossoverSourcePositiveContinuumCost !![z,u;0,w] x) • f u)=
        (∫ u : ℂ,Real.exp (-crossoverSourcePositiveContinuumCost !![z,u;0,w] x)) •
        ∫ v,f (v-m*(w-z)) ∂circularGaussian σ := by
  obtain ⟨A,m,V,hA,_,hSquare,hMass⟩ := exists_integral_crossoverSourcePositiveContinuumWeight_rankTwo x
  refine ⟨⟨(2*A)⁻¹,by positivity⟩,m,?_,?_⟩
  · change 0<(2*A)⁻¹
    positivity
  intro z w f K b hK hb hf h
  constructor
  · have hInt := integrable_schurPin_gaussian_of_exp_growth hA hK hb
      (Complex.normSq z+Complex.normSq w+V*Complex.normSq (w-z)) (m*(w-z)) f hf h
    refine hInt.congr ?_
    exact Eventually.of_forall fun u ↦ by
      change _=Real.exp (-crossoverSourcePositiveContinuumCost !![z,u;0,w] x) • f u
      rw [hSquare]
  · rw [hMass]
    exact integral_schurPin_gaussian_of_square hA _ _ _ (hSquare z w) f

end NHBandPoisson
