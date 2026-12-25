module

public import NHBandPoisson.RankOneDetRadialFourth
public import NHBandPoisson.PolynomialMean

/-! The fourth moment of the determinant retains degree twelve after
averaging under a law with the radial sign symmetry. -/

@[expose] public section

open Set MeasureTheory Polynomial
open scoped Matrix Polynomial

namespace NHBandPoisson

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]

noncomputable def radialContractionRadius (q s : ℝ) : ℝ := Real.sqrt (1-q*s^2)

theorem radialContractionRadius_sq {q s : ℝ} (hq : q≤1) (hs : s∈Icc (0:ℝ) 1) :
    radialContractionRadius q s ^2=1-q*s^2 := by
  apply Real.sq_sqrt
  have hs₁ : s^2≤1 := by nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
  exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hq (sq_nonneg s)).trans (by simpa using hs₁))

theorem exists_rankThreeRadialDet_meanFourthPolynomial (μ : Measure Ω) (A : Ω → Matrix I I ℂ)
    (u v : I → ℂ) (U V : Fin 2 → I → ℂ) {q : ℝ} (hq : q≤1)
    (hInt : ∀ s r : ℝ, Integrable (fun ω ↦ ‖rankThreeRadialDet (A ω) u v U V s r‖^4) μ)
    (hEven : ∀ s r : ℝ,
      (∫ ω, ‖rankThreeRadialDet (A ω) u v U V s (-r)‖^4 ∂μ)=
        ∫ ω, ‖rankThreeRadialDet (A ω) u v U V s r‖^4 ∂μ) :
    ∃ c : Fin 13 → ℂ, ∀ s∈Icc (0:ℝ) 1,
      vectorPolynomialEval c (s:ℂ)=
        (((∫ ω, ‖rankThreeRadialDet (A ω) u v U V s (radialContractionRadius q s)‖^4 ∂μ):ℝ):ℂ) := by
  let F (ω : Ω) (s r : ℝ) := ‖rankThreeRadialDet (A ω) u v U V s r‖^4
  let R := radialContractionRadius q
  let f (ω : Ω) (s : ℝ) : ℂ := (((F ω s (R s)+F ω s (-(R s)))/2 : ℝ):ℂ)
  have hF (s r : ℝ) : Integrable (fun ω ↦ F ω s r) μ := hInt s r
  have hf (s : ℝ) : Integrable (fun ω ↦ f ω s) μ :=
    Complex.ofRealCLM.integrable_comp (((hF s (R s)).add (hF s (-(R s)))).div_const 2)
  obtain ⟨p,hD,hp⟩ := exists_polynomial_integral_realInterval μ 12 f (fun s _ ↦ hf s) (fun ω ↦ by
    obtain ⟨p,hD,hp⟩ := exists_rankThreeRadialDet_symmFourthPolynomial (A ω) u v U V q
    exact ⟨p,hD,fun s hs ↦ hp s _ (radialContractionRadius_sq hq hs)⟩)
  refine ⟨fun i ↦ p.coeff i.val,fun s hs ↦ ?_⟩
  rw [vectorPolynomialEval_coeff hD,hp s hs]
  change (∫ ω, (((F ω s (R s)+F ω s (-(R s)))/2 : ℝ):ℂ) ∂μ)=
    (((∫ ω, F ω s (R s) ∂μ):ℝ):ℂ)
  rw [integral_complex_ofReal,integral_div,integral_add (hF s (R s)) (hF s (-(R s)))]
  have he : (∫ ω, F ω s (-(R s)) ∂μ)=∫ ω, F ω s (R s) ∂μ := hEven s (R s)
  rw [he]
  congr 1
  ring

end NHBandPoisson
