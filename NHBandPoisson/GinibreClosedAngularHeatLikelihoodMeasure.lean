module

public import NHBandPoisson.GinibreClosedHaarHeatMeasure
public import NHBandPoisson.GinibreAngularHeatDensityRatio
public import NHBandPoisson.GinibreAngularAbsoluteLikelihood

/-! The positive likelihood driving the retained determinant estimates
is exactly the absolute angular measure transported to the heat law. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {k l : ℕ}
local notation "G" => ComplexUnitary (Fin k)
local notation "Ω" => (Fin (l+1)→G)
local notation "M" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 5200000 in
theorem ginibreClosedHaarAbsoluteAngular_eq_spectralHeatLikelihood {τ d : ℝ}
    (hτ : 0<τ) (hd : 0<d) (cut : Ω→ℝ) (hCut : Measurable cut)
    (S : Ω→ℂ) (J : Ω→ℝ) (z : Ω→Fin (l+1)→M)
    (hJ : ∀ y,cut y≠0 → 0<J y)
    (hHeat : ∀ y,cut y≠0 → ∀ i,0<ginibreUnitaryHeatReal k τ (y i))
    (hR : Measurable (fun y ↦ ginibreAngularHeatRealError τ d (J y) (S y) (z y) y)) :
    let A := ginibreHeatGaussianPrefactor k τ
    let D := (d*A^(l+1))⁻¹
    let P := ginibreSpectralHeatKernel k ((l+1:ℝ)*τ) 1
    let R (y : Ω) := ginibreAngularHeatRealError τ d (J y) (S y) (z y) y
    let f (y : Ω) := cut y*Real.exp (S y).re/J y
    (ginibreClosedHaarIncrementMeasure k l).withDensity (fun y ↦ ENNReal.ofReal (f y)) =
      (P*ENNReal.ofReal D) •
        (ginibreSpectralHeatBridge k τ l).withDensity (ginibreAngularAbsoluteLikelihood cut R) := by
  intro A D P R f
  let μ := ginibreClosedHaarIncrementMeasure k l
  let H := ginibreSpectralHeatPathWeight (k:=k) (l:=l) τ
  let L := ginibreAngularAbsoluteLikelihood cut R
  have hP₀ : P≠0 :=
    (ginibreSpectralHeatKernel_one_pos _ (by positivity : 0<(l+1:ℝ)*τ)).ne'
  have hP₁ : P≠⊤ := ginibreSpectralHeatKernel_ne_top _ _ _
  have hA : 0<A := ginibreHeatGaussianPrefactor_pos k τ hτ
  have hD : 0<D := by unfold D; positivity
  have hL : Measurable L := measurable_ginibreAngularAbsoluteLikelihood cut R hCut hR
  have hH : Measurable H := measurable_ginibreSpectralHeatPathWeight τ
  have hForm : (fun y ↦ ENNReal.ofReal (f y))=H*(ENNReal.ofReal D • L) := by
    funext y
    change ENNReal.ofReal (f y)=H y*(ENNReal.ofReal D*L y)
    by_cases hy : cut y=0
    · simp only [f,L,ginibreAngularAbsoluteLikelihood,hy,zero_mul,zero_div,ENNReal.ofReal_zero,mul_zero]
    · let w := ∏ i,ginibreUnitaryHeatReal k τ (y i)
      have hw : 0<w := Finset.prod_pos fun i _ ↦ hHeat y hy i
      let a := w/(d*A^(l+1))
      have ha : 0<a := by unfold a; positivity
      have h := congrArg norm
        (exp_div_ginibreAngularHeatJacobian_eq hτ hd (hJ y hy) (S y) (z y) y (hHeat y hy))
      have hC : ‖ginibreComplexAngularMultiplier (R y) (S y).im‖=Real.exp (R y) := by
        simp [ginibreComplexAngularMultiplier,Complex.norm_exp,Complex.mul_re]
      simp only [Fintype.card_fin] at h
      change ‖Complex.exp (S y)/(J y:ℂ)‖=
        ‖(a:ℂ)*ginibreComplexAngularMultiplier (R y) (S y).im‖ at h
      have he : Real.exp (S y).re/J y=a*Real.exp (R y) := by
        simpa only [norm_div,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,
          abs_of_pos (hJ y hy),norm_mul,abs_of_pos ha,hC] using h
      have hH' : H y=ENNReal.ofReal w := by
        unfold H ginibreSpectralHeatPathWeight w ginibreSpectralHeatKernel
        rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (hHeat y hy i).le)]
      rw [hH',show f y=w*(D*(cut y*Real.exp (R y))) by
        unfold f
        rw [mul_div_assoc,he]
        unfold a D
        ring]
      rw [ENNReal.ofReal_mul hw.le,ENNReal.ofReal_mul hD.le]
      rfl
  have hHeatMeasure : P • ginibreSpectralHeatBridge k τ l=μ.withDensity H := by
    rw [ginibreSpectralHeatBridge_eq_closedHaar_withDensity]
    change P • (P⁻¹ • μ.withDensity H)=_
    rw [smul_smul,ENNReal.mul_inv_cancel hP₀ hP₁,one_smul]
  rw [hForm,withDensity_mul μ hH (hL.const_smul _),← hHeatMeasure,withDensity_smul_measure,
    withDensity_smul _ hL,smul_smul]

end NHBandPoisson
