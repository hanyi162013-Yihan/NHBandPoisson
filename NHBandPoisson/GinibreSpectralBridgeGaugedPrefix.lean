module

public import NHBandPoisson.GinibreSpectralBridgePrefixMoments
public import NHBandPoisson.GinibreCyclicGaugePrefixes
public import NHBandPoisson.GinibreUnitaryChordalDistance

/-! A gauge change whose endpoint factors have one-step energy
preserves the total-time second-moment bound for every prefix. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

local notation "G[" j "]" => ComplexUnitary (Fin j)

theorem ginibreUnitaryChordalLength_of_gauge_le {k : ℕ}
    {x y a b : G[k]} (h : y=a*x*b⁻¹) :
    ginibreUnitaryChordalLength x≤ginibreUnitaryChordalLength y+
      ginibreUnitaryChordalLength a+ginibreUnitaryChordalLength b := by
  have hx : x=a⁻¹*y*b := by rw [h]; group
  nth_rw 1 [hx]
  calc
    _ ≤ ginibreUnitaryChordalLength (a⁻¹*y)+ginibreUnitaryChordalLength b :=
      ginibreUnitaryChordalLength_mul_le _ _
    _ ≤ (ginibreUnitaryChordalLength a⁻¹+ginibreUnitaryChordalLength y)+
        ginibreUnitaryChordalLength b :=
      add_le_add_left (ginibreUnitaryChordalLength_mul_le _ _) _
    _ = _ := by rw [ginibreUnitaryChordalLength_inv,add_comm (ginibreUnitaryChordalLength a)]

theorem ginibreAngularStepEnergy_of_gauge_le {k : ℕ}
    {x y a b : G[k]} (h : y=a*x*b⁻¹) :
    ginibreAngularStepEnergy x≤3*(ginibreAngularStepEnergy y+
      ginibreAngularStepEnergy a+ginibreAngularStepEnergy b) := by
  have hx := ginibreUnitaryChordalLength_of_gauge_le h
  have hs := pow_le_pow_left₀ (ginibreUnitaryChordalLength_nonneg x) hx 2
  unfold ginibreUnitaryChordalLength at hs
  rw [Real.sq_sqrt (ginibreAngularStepEnergy_nonneg _)] at hs
  have hY := Real.sq_sqrt (ginibreAngularStepEnergy_nonneg y)
  have hA := Real.sq_sqrt (ginibreAngularStepEnergy_nonneg a)
  have hB := Real.sq_sqrt (ginibreAngularStepEnergy_nonneg b)
  let r := Real.sqrt (ginibreAngularStepEnergy y)
  let s := Real.sqrt (ginibreAngularStepEnergy a)
  let t := Real.sqrt (ginibreAngularStepEnergy b)
  have hEq : (r+s+t)^2+(r-s)^2+(r-t)^2+(s-t)^2=3*(r^2+s^2+t^2) := by ring
  have h' : (r+s+t)^2≤3*(r^2+s^2+t^2) := by
    linarith only [hEq,sq_nonneg (r-s),sq_nonneg (r-t),sq_nonneg (s-t)]
  have h'' := hs.trans h'
  simpa only [r,s,t,hY,hA,hB] using h''

set_option maxHeartbeats 2300000 in
theorem exists_ginibreSpectralHeatBridge_gauged_prefix_energy_le (k : ℕ) (hk : 0<k) {B : ℝ}
    (hB : 0≤B) :
    ∃ T C : ℝ, 0<T ∧ 0<C ∧ ∀ τ : ℝ, 0<τ → ∀ l m : ℕ, 0<m → ∀ hm : m≤l,
      (l+1:ℝ)*τ≤T →
      let Ω := Fin (l+1) → G[k]
      let ν := ginibreSpectralHeatBridge k τ l
      ∀ S : Set Ω, MeasurableSet S →
      ∀ γ a : Ω → Fin (l+1) → G[k],
        Measurable a →
        (∀ x∈S, ∀ i, x i=a x ((finRotate (l+1)).symm i)*γ x i*(a x i)⁻¹) →
        (∀ i, (∫⁻ x, ENNReal.ofReal (ginibreAngularStepEnergy (a x i)) ∂ν)≤ENNReal.ofReal (B*τ)) →
        (∫⁻ x in S, ENNReal.ofReal (ginibreAngularStepEnergy
          (ginibreOrderedFinProduct (γ x ∘ Fin.castLE (show m≤l+1 by omega)))) ∂ν)≤
          ENNReal.ofReal (C*((l+1:ℝ)*τ)) := by
  obtain ⟨T,hT,hP⟩ := exists_ginibreSpectralHeatBridge_prefix_energy_moments_le k hk
  obtain ⟨A,hA,hPref⟩ := hP 1
  refine ⟨T,3*(A+2*B),hT,by positivity,?_⟩
  intro τ hτ l m hm₀ hm hSmall Ω ν S hS γ a ha hGauge hOne
  let t := (l+1:ℝ)*τ
  let e := Fin.castLE (show m≤l+1 by omega)
  let g (x : Ω) := ginibreOrderedFinProduct (γ x ∘ e)
  let f (x : Ω) := ginibreOrderedFinProduct (x ∘ e)
  let b (j : ℕ) (x : Ω) := ginibreCyclicGaugeEndpoint (a x) j
  let F (x : Ω) := ENNReal.ofReal (ginibreAngularStepEnergy (f x))
  let H (j : ℕ) (x : Ω) := ENNReal.ofReal (ginibreAngularStepEnergy (b j x))
  have hg (x : Ω) (hx : x∈S) : f x=b 0 x*g x*(b m x)⁻¹ := by
    have he (i : Fin m) : x (e i)=
        a x ((finRotate (l+1)).symm (e i))*γ x (e i)*(a x (e i))⁻¹ :=
      hGauge x hx (e i)
    unfold f
    have he' : x ∘ e = fun i : Fin m ↦
        a x ((finRotate (l+1)).symm (e i))*γ x (e i)*(a x (e i))⁻¹ := funext he
    rw [he']
    exact ginibreOrderedFinProduct_prefix_cyclicGauge (show m≤l+1 by omega) (γ x) (a x)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp
    (measurable_ginibreAngularStepEnergy.comp
      ((measurable_ginibreOrderedFinProduct _).comp
        (measurable_pi_iff.mpr (fun i ↦ measurable_pi_apply (e i)))))
  have hH (j : ℕ) : Measurable (H j) := ENNReal.measurable_ofReal.comp
    (measurable_ginibreAngularStepEnergy.comp (measurable_pi_iff.mp ha _))
  have hPt : ∀ᵐ x ∂ν.restrict S, ENNReal.ofReal (ginibreAngularStepEnergy (g x))≤
      3*(F x+H 0 x+H m x) := by
    filter_upwards [ae_restrict_mem hS] with x hx
    have h := ginibreAngularStepEnergy_of_gauge_le (hg x hx)
    apply (ENNReal.ofReal_le_ofReal h).trans_eq
    unfold F H
    rw [ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_add (add_nonneg (ginibreAngularStepEnergy_nonneg _) (ginibreAngularStepEnergy_nonneg _))
        (ginibreAngularStepEnergy_nonneg _),
      ENNReal.ofReal_add (ginibreAngularStepEnergy_nonneg _) (ginibreAngularStepEnergy_nonneg _)]
    norm_num
  have hF' : (∫⁻ x, F x ∂ν)≤ENNReal.ofReal (A*t) := by
    simpa only [pow_one] using (hPref τ hτ l m hm₀ hm hSmall)
  have hH' (j : ℕ) : (∫⁻ x, H j x ∂ν)≤ENNReal.ofReal (B*t) := by
    refine (hOne _).trans (ENNReal.ofReal_le_ofReal ?_)
    have hL : 1≤(l+1:ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg l)
    have ht : τ≤t := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL hτ.le
    exact mul_le_mul_of_nonneg_left ht hB
  refine (lintegral_mono_ae hPt).trans ?_
  have hSum : Measurable (fun x : Ω ↦ F x+H 0 x+H m x) := (hF.add (hH 0)).add (hH m)
  have hSum₀ : Measurable (fun x : Ω ↦ F x+H 0 x) := hF.add (hH 0)
  rw [lintegral_const_mul _ hSum,lintegral_add_left hSum₀,lintegral_add_left hF]
  calc
    _ ≤ 3*(ENNReal.ofReal (A*t)+ENNReal.ofReal (B*t)+ENNReal.ofReal (B*t)) := by
      exact mul_le_mul' le_rfl (add_le_add
        (add_le_add ((lintegral_mono' Measure.restrict_le_self le_rfl).trans hF')
          ((lintegral_mono' Measure.restrict_le_self le_rfl).trans (hH' 0)))
        ((lintegral_mono' Measure.restrict_le_self le_rfl).trans (hH' m)))
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring

end NHBandPoisson
