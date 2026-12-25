module

public import NHBandPoisson.GibbsCoordinateEnergy
public import NHBandPoisson.PhaseArcInterpolation
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Polynomial interpolation bounds the Gibbs weight after a positive
coordinate interaction is amplified. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def phaseGibbsWeight (A : Matrix I I ℂ) (J : Finset I) (κ W : ℝ)
    (Φ : (I → ℂ) → ℝ) : (I → ℂ) → ℝ≥0∞ :=
  (phaseGibbsDomain J).indicator (fun g ↦ ENNReal.ofReal (Φ g)*
    ENNReal.ofReal (Real.exp (-W*phaseGibbsEnergy A J κ g)))

theorem measurable_phaseGibbsWeight (A : Matrix I I ℂ) (J : Finset I) (κ W : ℝ)
    {Φ : (I → ℂ) → ℝ} (hΦ : Measurable Φ) : Measurable (phaseGibbsWeight A J κ W Φ) :=
  (hΦ.ennreal_ofReal.mul (Real.measurable_exp.comp
    (measurable_const.mul (measurable_phaseGibbsEnergy A J κ))).ennreal_ofReal).indicator
      (measurableSet_phaseGibbsDomain J)

def phaseContractionInterval (ε : ℝ) : Set ℝ :=
  Icc (1-2*ε) (1-ε)

noncomputable def phaseContractionInterpolationConstant (D : ℕ) (ε : ℝ) : ℝ :=
  ((8*((D:ℝ)+1))^D*(2*((D:ℝ)+1)^2))/ε^(D+1)

private theorem prefactor_le_contractionAverage {D : ℕ} {ε : ℝ} (hε : 0<ε) (hε' : ε<1/2)
    {Φ : (I → ℂ) → ℝ} (hΦ : ∀ g, 0≤Φ g) (hM : Measurable Φ) (i : I) (g : I → ℂ)
    (p : Fin (D+1) → ℂ) (h₁ : vectorPolynomialEval p 1=(Φ g:ℂ))
    (hP : ∀ s∈phaseContractionInterval ε,
      vectorPolynomialEval p (s:ℂ)=(Φ (phaseScaleCoordinate i s g):ℂ)) :
    ENNReal.ofReal (Φ g)≤ENNReal.ofReal (phaseContractionInterpolationConstant D ε)*
      ∫⁻ s in phaseContractionInterval ε, ENNReal.ofReal (Φ (phaseScaleCoordinate i s g)) := by
  let U := phaseContractionInterval ε
  let C := phaseContractionInterpolationConstant D ε
  let R (s : ℝ) := Φ (phaseScaleCoordinate i s g)
  let Q (s : ℝ) := ‖vectorPolynomialEval p (s:ℂ)‖
  have hC : 0≤C := by dsimp [C,phaseContractionInterpolationConstant]; positivity
  have hR (s : ℝ) (hs : s∈U) : Q s=R s := by
    dsimp [Q,R]
    rw [hP s hs,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hΦ _)]
  have hCont : Continuous Q := ((continuous_vectorPolynomialEval p).comp Complex.continuous_ofReal).norm
  have hI : IntegrableOn Q U volume := hCont.continuousOn.integrableOn_compact isCompact_Icc
  have hAe : Q =ᵐ[(volume : Measure ℝ).restrict U] R := by
    filter_upwards [ae_restrict_mem (show MeasurableSet U from measurableSet_Icc)] with s hs
    exact hR s hs
  have hIr : IntegrableOn R U volume := hI.congr hAe
  have hNorm := norm_vectorPolynomialEval_le_integral_realInterval p
    (u := 1-2*ε) (v := 1-ε) (by linarith) (by linarith) (by linarith) 1 (by simp)
  rw [h₁,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hΦ _),
    show 1-ε-(1-2*ε)=ε by ring] at hNorm
  change Φ g≤C*(∫ s in U, Q s) at hNorm
  rw [integral_congr_ae hAe] at hNorm
  have h := ENNReal.ofReal_le_ofReal hNorm
  rw [ENNReal.ofReal_mul hC,ofReal_integral_eq_lintegral_ofReal hIr
    (ae_of_all _ (fun s ↦ hΦ _))] at h
  exact h

theorem phaseGibbsWeight_mul_exp_interaction_le {D : ℕ} {ε W κ : ℝ} (hε : 0<ε) (hε' : ε<1/2)
    (hW : 0≤W) (hκ : 0≤κ) (A : Matrix I I ℂ) (hA : A.IsHermitian) (J : Finset I)
    {Φ : (I → ℂ) → ℝ} (hΦ : ∀ g, 0≤Φ g) (hM : Measurable Φ) (i : I) (hDiag : 0≤(A i i).re)
    (g : I → ℂ) (hg : g∈phaseGibbsDomain J) (hR : 0<phaseGibbsInteraction A ε g i)
    (p : Fin (D+1) → ℂ) (h₁ : vectorPolynomialEval p 1=(Φ g:ℂ))
    (hP : ∀ s∈phaseContractionInterval ε,
      vectorPolynomialEval p (s:ℂ)=(Φ (phaseScaleCoordinate i s g):ℂ)) :
    phaseGibbsWeight A J κ W Φ g*ENNReal.ofReal (Real.exp (ε*W*phaseGibbsInteraction A ε g i))≤
      ENNReal.ofReal (phaseContractionInterpolationConstant D ε)*
        ∫⁻ s in phaseContractionInterval ε, phaseGibbsWeight A J κ W Φ (phaseScaleCoordinate i s g) := by
  let C := ENNReal.ofReal (phaseContractionInterpolationConstant D ε)
  let R := phaseGibbsInteraction A ε g i
  let V := phaseGibbsEnergy A J κ
  let U := phaseContractionInterval ε
  let Z (s : ℝ) := ENNReal.ofReal (Φ (phaseScaleCoordinate i s g))
  let E := ENNReal.ofReal (Real.exp (-W*V g))*ENNReal.ofReal (Real.exp (ε*W*R))
  have hZ : Measurable Z :=
    (hM.comp ((measurable_phaseScaleCoordinate i).comp (measurable_id.prodMk measurable_const))).ennreal_ofReal
  have hPoint (s : ℝ) (hs : s∈U) :
      Z s*E≤phaseGibbsWeight A J κ W Φ (phaseScaleCoordinate i s g) := by
    have hs₀ : 0≤s := by linarith [hs.1]
    have hs₁ : s≤1 := by linarith [hs.2]
    have hg' := phaseScaleCoordinate_mem_phaseGibbsDomain J i hs₀ hs₁ hg
    have hV := phaseGibbsEnergy_contraction_le A hA J hκ hg i hs₀ hs.1 hs₁ hDiag
    rw [phaseGibbsWeight,indicator_of_mem hg']
    apply mul_le_mul_of_nonneg_left _ zero_le
    dsimp [E,R,V]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hLower : ε≤1-s := by linarith [hs.2]
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLower hW) hR.le
    nlinarith only [hh,mul_le_mul_of_nonneg_left hV hW]
  rw [phaseGibbsWeight,indicator_of_mem hg]
  change (ENNReal.ofReal (Φ g)*ENNReal.ofReal (Real.exp (-W*V g)))*
    ENNReal.ofReal (Real.exp (ε*W*R)) ≤ C*(∫⁻ s in U, _)
  rw [mul_assoc]
  calc
    _ ≤ (C*(∫⁻ s in U, Z s))*E := mul_le_mul_of_nonneg_right
      (prefactor_le_contractionAverage hε hε' hΦ hM i g p h₁ hP) zero_le
    _ = C*(∫⁻ s in U, Z s*E) := by rw [lintegral_mul_const _ hZ,mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ zero_le
      apply lintegral_mono_ae
      exact (ae_restrict_mem (show MeasurableSet U from measurableSet_Icc)).mono hPoint

end NHBandPoisson
