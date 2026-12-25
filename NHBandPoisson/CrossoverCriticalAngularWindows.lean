module

public import NHBandPoisson.GinibreSpectralHeatBridge
public import NHBandPoisson.GinibreSpectralHeatTimeContinuity
public import NHBandPoisson.GinibreHeatStepExponentialEnergy
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! At positive total bridge time the return-density ratio on a
window is bounded. A fixed tilt of one short heat step costs order
its time. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

theorem exists_ginibreSpectralHeatBridge_window_bound_of_time_mem (k : ℕ)
    {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    ∃ C > (0:ℝ), ∀ {t : ℝ}, 0<t → ∀ m n : ℕ,
      ((m+n:ℕ)+1:ℝ)≤3*(n+1:ℝ) →
      a≤((m+n:ℕ)+1:ℝ)*t → ((m+n:ℕ)+1:ℝ)*t≤b →
      ∀ (s : Fin (m+n+1)) (f : (Fin m→G[k])→ℝ≥0∞), Measurable f →
      let ν := ginibreSpectralHeatBridge k t (m+n)
      let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
      let e := ginibreCyclicWindowIndex (show m≤m+n+1 by omega) s
      (∫⁻ x, f (x ∘ e) ∂ν)≤ENNReal.ofReal C*(∫⁻ x, f x ∂Measure.pi (fun _ : Fin m ↦ η)) := by
  let p (t : ℝ) := ginibreUnitaryHeatReal k t (1:G[k])
  have ha₀ : 0<a/3 := by positivity
  have h₀b : a/3≤b := (by linarith : a/3≤a).trans hab
  have hCont : ContinuousOn p (Icc (a/3) b) := by
    intro t ht
    have hc := continuousAt_ginibreUnitaryHeatReal_joint k (t,(1:G[k])) (ha₀.trans_le ht.1)
    exact (hc.comp (f:=fun r : ℝ ↦ (r,(1:G[k])))
      (continuous_id.prodMk continuous_const).continuousAt).continuousWithinAt
  obtain ⟨l,hl,hL⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h₀b) hCont
  obtain ⟨u,hu,hU⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h₀b) hCont
  have hPos (r : ℝ) (hr : r∈Icc (a/3) b) : 0<p r :=
    ENNReal.ofReal_pos.mp (ginibreSpectralHeatKernel_one_pos (k:=k) r (ha₀.trans_le hr.1))
  refine ⟨p u/p l,div_pos (hPos u hu) (hPos l hl),?_⟩
  intro t ht m n hCount hLow hUp s f hf ν η e
  let r := (n+1:ℝ)*t
  let T := ((m+n:ℕ)+1:ℝ)*t
  have hr : 0<r := by dsimp only [r]; positivity
  have hT : 0<T := by dsimp only [T]; positivity
  have hrt : r≤T := by
    apply mul_le_mul_of_nonneg_right _ ht.le
    exact add_le_add (by exact_mod_cast Nat.le_add_left n m) le_rfl
  have hTr : T≤3*r := by
    dsimp only [T,r]
    exact (mul_le_mul_of_nonneg_right hCount ht.le).trans_eq (by ring)
  have hRI : r∈Icc (a/3) b := ⟨by linarith only [hLow,hTr],hrt.trans hUp⟩
  have hTI : T∈Icc (a/3) b := ⟨(show a/3≤a by linarith only [ha]).trans hLow,hUp⟩
  have hUpper : (ginibreSpectralHeatKernel k r (1:G[k])).toReal≤p u/(r^((0:ℝ))) := by
    simp only [Real.rpow_zero,div_one]
    change (ENNReal.ofReal (p r)).toReal≤_
    rw [ENNReal.toReal_ofReal (hPos r hRI).le]
    exact hU hRI
  have hLower : p l/(T^((0:ℝ)))≤(ginibreSpectralHeatKernel k T (1:G[k])).toReal := by
    simp only [Real.rpow_zero,div_one]
    change _≤(ENNReal.ofReal (p T)).toReal
    rw [ENNReal.toReal_ofReal (hPos T hTI).le]
    exact hL hTI
  have h := lintegral_ginibreNormalizedUnitaryBridge_window_le_of_peak k (ginibreSpectralHeatKernel k)
    (measurable_ginibreSpectralHeatKernel k) (ginibreKernelConvolutionSemigroup_spectralHeat k)
    ginibreSpectralHeatKernel_inv (fun r _ v ↦ ginibreSpectralHeatKernel_ne_top k r v)
    ht (show (0:ℝ)≤0 from le_rfl) (hPos l hl) (hPos u hu).le m n hCount hUpper hLower s f hf
  simpa only [ν,η,e,ginibreSpectralHeatBridge,Real.rpow_zero,mul_one] using h

theorem exists_ginibreSpectralHeatStep_fixed_exponentialEnergy_le (k : ℕ) (hk : 0<k)
    {A : ℝ} (hA : 0≤A) :
    ∃ t₀ C : ℝ, 0<t₀ ∧ 0≤C ∧ ∀ {t : ℝ}, 0<t → t≤t₀ →
      (∫⁻ x, ENNReal.ofReal (Real.exp (A*ginibreAngularStepEnergy x))
        ∂(H[k]).withDensity (ginibreSpectralHeatKernel k t))≤ENNReal.ofReal (Real.exp (C*t)) := by
  obtain ⟨s,α,M,hs,hα,hM,Hexp⟩ := exists_ginibreSpectralHeatStep_exponentialEnergy_le k hk
  let C := A*M/α
  refine ⟨min s (α/(1+A)),C,lt_min hs (by positivity),by dsimp only [C]; positivity,?_⟩
  intro t ht hSmall
  let ν := (H[k]).withDensity (ginibreSpectralHeatKernel k t)
  let θ := A*t/α
  have hθ : 0≤θ := by dsimp only [θ]; positivity
  have hθ₁ : θ≤1 := by
    apply (div_le_iff₀ hα).mpr
    have h := (le_div_iff₀ (show 0<1+A by positivity)).mp (hSmall.trans (min_le_right _ _))
    nlinarith only [h,ht]
  let F (x : G[k]) := ENNReal.ofReal (Real.exp (α*ginibreAngularStepEnergy x/t))
  have hF : Measurable F :=
    ((measurable_ginibreAngularStepEnergy.const_mul α).div_const t).exp.ennreal_ofReal
  have hDom (x : G[k]) : ENNReal.ofReal (Real.exp (A*ginibreAngularStepEnergy x))≤
      1+ENNReal.ofReal θ*F x := by
    have heq : θ*(α*ginibreAngularStepEnergy x/t)=A*ginibreAngularStepEnergy x := by
      dsimp only [θ]
      field_simp
    have h := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (α*ginibreAngularStepEnergy x/t))
      (sub_nonneg.mpr hθ₁) hθ (show 1-θ+θ=1 by ring)
    simp only [smul_eq_mul,mul_zero,zero_add,heq,Real.exp_zero,mul_one] at h
    calc
      _ ≤ ENNReal.ofReal (1+θ*Real.exp (α*ginibreAngularStepEnergy x/t)) :=
        ENNReal.ofReal_le_ofReal (by linarith only [h,hθ])
      _ = _ := by rw [ENNReal.ofReal_add zero_le_one (by positivity),ENNReal.ofReal_one,ENNReal.ofReal_mul hθ]
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_ginibreSpectralHeatStep k t ht
  refine (lintegral_mono hDom).trans ?_
  change (∫⁻ x, 1+ENNReal.ofReal θ*F x ∂ν)≤_
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,lintegral_const_mul _ hF]
  refine (add_le_add le_rfl (mul_le_mul' le_rfl (Hexp t ht (hSmall.trans (min_le_left _ _))))).trans ?_
  rw [← ENNReal.ofReal_mul hθ,← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have heq : θ*M=C*t := by dsimp only [θ,C]; ring
  rw [heq,add_comm 1]
  exact Real.add_one_le_exp _

end NHBandPoisson
