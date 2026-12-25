module

public import NHBandPoisson.CrossoverSchurPinOrbitalMass
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Full-plane mass of the unnormalized upper Schur source after one
common Haar change of frame. Time averaging gives the sharp one-site
bound for every positive continuum frame path. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ComplexOrder ENNReal NNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "I" => Fin 2
local notation "M" => Matrix I I ℂ
local notation "U" => ComplexUnitary I
local notation "X" => C(unitInterval,Fin 2→ℝ) × C(unitInterval,Fin 2→Fin 2→ℂ)

theorem continuous_crossoverSchurPinRotatedSource (z w : ℂ) :
    Continuous (fun p : U × ℂ ↦ crossoverSchurPinRotatedSource p.1 z w p.2) := by
  have hU : Continuous (fun p : U × ℂ ↦ p.1.val) := continuous_subtype_val.comp continuous_fst
  have hT : Continuous (fun p : U × ℂ ↦ (!![z,p.2;0,w] : M)) := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_snd
  exact (hU.matrix_conjTranspose.matrix_mul hT).matrix_mul hU

/-- Whole-plane Haar-averaged source mass, uniform over all paths and
all microscopic diagonal marks. Constant positive Grams attain the bound
by the one-site formula. -/
theorem lintegral_haar_pin_crossoverSourcePositiveContinuumCost (x : X) (z w : ℂ) :
    (∫⁻ u : U, (∫⁻ v : ℂ, ENNReal.ofReal (Real.exp (-crossoverSourcePositiveContinuumCost
      (crossoverSchurPinRotatedSource u z w v) x))) ∂complexUnitaryHaar I) ≤
      ENNReal.ofReal (Real.pi*Real.exp (-(Complex.normSq z+Complex.normSq w))) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let _ : IsProbabilityMeasure μ := ⟨by simp [μ,Real.volume_Ioc]⟩
  let ν := (complexUnitaryHaar I).prod (volume : Measure ℂ)
  let Y := U × ℂ
  let p := projIcc (0:ℝ) 1 zero_le_one
  let F (t : ℝ) := crossoverSourcePositiveStateGram x (p t)
  let T (y : Y) := crossoverSchurPinRotatedSource y.1 z w y.2
  let H (q : Y × ℝ) := -(crossoverSourcePositiveMassTrace (T q.1) (F q.2,F q.2)).re
  have hF : Continuous F := (crossoverSourcePositiveStateGram x).continuous.comp continuous_projIcc
  have hFinv : Continuous (fun t ↦ (F t)⁻¹) := by
    refine continuous_iff_continuousAt.mpr (fun t ↦ ContinuousAt.comp ?_ hF.continuousAt)
    apply continuousAt_matrix_inv
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (crossoverSourcePositiveStateGram_posDef x (p t)).det_pos.ne'
  have hT := (continuous_crossoverSchurPinRotatedSource z w).comp (continuous_fst (Y := ℝ))
  have hH : Continuous H := Complex.continuous_re.comp
    ((((hT.matrix_conjTranspose.matrix_mul (hF.comp continuous_snd)).matrix_mul hT).matrix_mul
      (hFinv.comp continuous_snd)).matrix_trace) |>.neg
  let f (q : Y × ℝ) := ENNReal.ofReal (Real.exp (H q))
  have hf : Measurable f := hH.rexp.measurable.ennreal_ofReal
  have int (g : ℝ → ℝ) (hg : Continuous g) : Integrable g μ :=
    (hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hmean (y : Y) : (∫ t, H (y,t) ∂μ) = -crossoverSourcePositiveContinuumCost (T y) x := by
    rw [show (∫ t, H (y,t) ∂μ) = -(∫ t, (crossoverSourcePositiveMassTrace (T y) (F t,F t)).re ∂μ)
      from integral_neg _]
    congr 1
    let B := crossoverSourcePositiveStateTrace (T y) x
    have hi : IntervalIntegrable (fun t ↦ B (p t)) volume 0 1 := (B.continuous.comp continuous_projIcc).intervalIntegrable _ _
    change _ = Complex.reCLM (∫ t in (0:ℝ)..1, B (p t))
    rw [← Complex.reCLM.intervalIntegral_comp_comm hi,intervalIntegral.integral_of_le zero_le_one]
    rfl
  have hpt (y : Y) : ENNReal.ofReal (Real.exp (-crossoverSourcePositiveContinuumCost (T y) x)) ≤
      ∫⁻ t, f (y,t) ∂μ := by
    have h : Continuous (fun t : ℝ ↦ H (y,t)) := hH.comp (continuous_const.prodMk continuous_id)
    have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all μ (fun t ↦ mem_univ (H (y,t)))) (int _ h) (int _ h.rexp)
    rw [hmean] at hj
    exact (ENNReal.ofReal_le_ofReal hj).trans_eq (ofReal_integral_eq_lintegral_ofReal (int _ h.rexp)
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _))
  calc
    _ ≤ ∫⁻ u : U, (∫⁻ v : ℂ, ∫⁻ t, f ((u,v),t) ∂μ) ∂complexUnitaryHaar I :=
      lintegral_mono (fun u ↦ lintegral_mono (fun v ↦ hpt (u,v)))
    _ = ∫⁻ y, ∫⁻ t, f (y,t) ∂μ ∂ν := (lintegral_prod _ hf.lintegral_prod_right'.aemeasurable).symm
    _ = ∫⁻ t, ∫⁻ y, f (y,t) ∂ν ∂μ := lintegral_lintegral_swap hf.aemeasurable
    _ = _ := by
      have he t : (∫⁻ y, f (y,t) ∂ν) = ENNReal.ofReal (Real.pi*Real.exp (-(Complex.normSq z+Complex.normSq w))) := by
        rw [show ν = (complexUnitaryHaar I).prod volume from rfl,lintegral_prod (fun y : U × ℂ ↦ f (y,t))
          (hf.comp (measurable_id.prodMk measurable_const)).aemeasurable]
        exact lintegral_haar_pin_rotatedSource_one_site (crossoverSourcePositiveStateGram_posDef x (p t)) z w
      simp_rw [he,lintegral_const,measure_univ,mul_one]

end NHBandPoisson
