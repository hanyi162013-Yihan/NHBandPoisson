module

public import NHBandPoisson.GinibreHeatLocalEnvelope
public import NHBandPoisson.GinibreHaarGaussianStep

/-! Measurable class tests transfer the local heat majorant and
the wrapped Gaussian exit estimate to the probability step law. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "A" => AddCircle (2*Real.pi)
local notation "U[" j "]" => ComplexUnitary (Fin j)
local notation "H[" j "]" => complexUnitaryHaar (Fin j)

theorem ginibreSpectralHeatKernel_conj {k : ℕ} (t : ℝ) (ht : 0<t) (u v : U[k]) :
    ginibreSpectralHeatKernel k t (u*v*u⁻¹)=ginibreSpectralHeatKernel k t v := by
  unfold ginibreSpectralHeatKernel ginibreUnitaryHeatReal
  rw [ginibreUnitarySpectralHeat_conj t ht]

theorem exists_ginibreSpectralHeatStep_local_majorant (k : ℕ) :
    ∃ ε C : ℝ, 0<ε ∧ 0<C ∧ ∀ t : ℝ, 0<t → t≤1 →
      ∀ f : U[k] → ℝ≥0∞, Measurable f →
        (∀ u v : U[k], f (u*v*u⁻¹)=f v) →
        (∀ u : U[k], ε≤ginibreAngularStepEnergy u → f u=0) →
      (∫⁻ u, f u ∂(H[k]).withDensity (ginibreSpectralHeatKernel k t)) ≤
        ENNReal.ofReal (C*t^(-((k:ℝ)^2/2)))*
          ∫⁻ u, f u*ginibreHaarAngularStep (1/(2*t)) u ∂H[k] := by
  let δ := ginibreHeatChartRadius k
  let ε := (4/Real.pi^2)*δ^2
  have hδ : 0<δ := ginibreHeatChartRadius_pos k
  have hE : 0<ε := by unfold ε; positivity
  obtain ⟨C,hC,hLoc⟩ := exists_ginibreHeatAngleReadout_gaussian_upper k
  refine ⟨ε,C,hE,hC,fun t ht ht₁ f hf hClass hSupp ↦ ?_⟩
  let p := ginibreSpectralHeatKernel k t
  let G := ginibreHaarAngularStep (k:=k) (1/(2*t))
  let D := ENNReal.ofReal (C*t^(-((k:ℝ)^2/2)))
  let W (x : Fin k → A) := ENNReal.ofReal (ginibreCircularWeylWeight x)
  have hP : Measurable p := measurable_ginibreSpectralHeatKernel k t
  have hG : Measurable G := measurable_ginibreHaarAngularStep _
  have hGC (u v : U[k]) : G (u*v*u⁻¹)=G v := by
    unfold G ginibreHaarAngularStep
    rw [ginibreAngularStepEnergy_conj]
  have hL (x : Fin k → A) : let u := ginibreAngleDiagonalUnitary x
      W x*(p u*f u) ≤ D*(W x*(f u*G u)) := by
    dsimp only
    let u := ginibreAngleDiagonalUnitary x
    change W x*(p u*f u)≤D*(W x*(f u*G u))
    by_cases hu : ε≤ginibreAngularStepEnergy u
    · simp [hSupp u hu]
    · obtain ⟨θ,hθ,hx⟩ := exists_ginibrePrincipalAngles x
      have hEnergy := ginibreAngularStepEnergy_principal_bounds θ hθ
      rw [hx] at hEnergy
      have hθ' (i : Fin k) : |θ i|<δ := by
        by_contra h
        have hi : δ^2≤(θ i)^2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ hδ.le (le_of_not_gt h) 2
        have hy := hi.trans (Finset.single_le_sum (fun j _ ↦ sq_nonneg (θ j)) (Finset.mem_univ i))
        exact hu ((mul_le_mul_of_nonneg_left hy (by positivity : 0≤4/Real.pi^2)).trans hEnergy.1)
      have hB := hLoc t θ ht ht₁ hθ'
      have hP' : p u≤D*G u := by
        unfold p G D ginibreSpectralHeatKernel ginibreHaarAngularStep
        rw [← ENNReal.ofReal_mul (by positivity : 0≤C*t^(-((k:ℝ)^2/2)))]
        apply ENNReal.ofReal_le_ofReal
        unfold ginibreHeatAngleReadout at hB
        rw [hx] at hB
        have hExp : Real.exp (-(∑ i : Fin k, (θ i)^2)/(2*t)) ≤
            Real.exp (-(1/(2*t))*ginibreAngularStepEnergy u) := by
          apply Real.exp_le_exp.mpr
          rw [show -(1/(2*t))*ginibreAngularStepEnergy u = -ginibreAngularStepEnergy u/(2*t) by ring]
          exact div_le_div_of_nonneg_right (neg_le_neg hEnergy.2) (by positivity)
        exact (Complex.re_le_norm _).trans (hB.trans
          (mul_le_mul_of_nonneg_left hExp (by positivity)))
      exact (mul_le_mul' le_rfl (mul_le_mul' hP' le_rfl)).trans_eq (by ac_rfl)
  rw [lintegral_withDensity_eq_lintegral_mul _ hP hf]
  rw [lintegral_ginibreUnitaryHaar_class_function (p*f) (hP.mul hf)
      (fun u v ↦ by change p (u*v*u⁻¹)*f (u*v*u⁻¹)=p v*f v
                    rw [hClass,show p (u*v*u⁻¹)=p v from ginibreSpectralHeatKernel_conj t ht u v]),
    lintegral_ginibreUnitaryHaar_class_function (fun u ↦ f u*G u) (hf.mul hG)
      (fun u v ↦ by rw [hClass,hGC])]
  rw [← mul_left_comm,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul' le_rfl (lintegral_mono hL)

theorem exists_ginibreSpectralHeatStep_exit_bound (k : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∃ t₀ C b : ℝ, 0<t₀ ∧ 0<C ∧ 0<b ∧ ∀ t : ℝ, 0<t → t≤t₀ →
      ((H[k]).withDensity (ginibreSpectralHeatKernel k t))
        {u : U[k] | ε≤ginibreAngularStepEnergy u} ≤ ENNReal.ofReal (C*Real.exp (-b/t)) := by
  let b := ε/8
  let m := (k:ℝ)^2/2
  have hb : 0<b := by unfold b; positivity
  obtain ⟨T,hT,hAbsorb⟩ := ginibreHeat_neg_rpow_absorb m b hb
  obtain ⟨C,hC,hBound⟩ := exists_ginibreHeatAngleReadout_weighted_bound k
  refine ⟨min 1 T,C,b,lt_min zero_lt_one hT,hC,hb,fun t ht ht₀ ↦ ?_⟩
  let S : Set U[k] := {u | ε≤ginibreAngularStepEnergy u}
  let p := ginibreSpectralHeatKernel k t
  classical
  let f := S.indicator p
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_ginibreAngularStepEnergy
  have hf : Measurable f := (measurable_ginibreSpectralHeatKernel k t).indicator hS
  have hFC (u v : U[k]) : f (u*v*u⁻¹)=f v := by
    unfold f Set.indicator
    have h (v : U[k]) : v∈S ↔ ε≤ginibreAngularStepEnergy v := Iff.rfl
    simp only [h,ginibreAngularStepEnergy_conj,ginibreSpectralHeatKernel_conj t ht,p]
  rw [withDensity_apply _ hS,← lintegral_indicator hS,
    lintegral_ginibreUnitaryHaar_class_function f hf hFC]
  have hPoint (x : Fin k → A) : ENNReal.ofReal (ginibreCircularWeylWeight x)*
      f (ginibreAngleDiagonalUnitary x)≤ENNReal.ofReal (C*Real.exp (-b/t)) := by
    let u := ginibreAngleDiagonalUnitary x
    by_cases hu : u∈S
    · rw [show f u=p u from indicator_of_mem hu _]
      have hP : p u=ENNReal.ofReal (‖ginibreUnitarySpectralHeat k t u‖) := by
        unfold p ginibreSpectralHeatKernel
        rw [← ofReal_ginibreUnitaryHeatReal k t ht u,Complex.norm_real,
          Real.norm_of_nonneg (ginibreUnitaryHeatReal_nonneg t ht u)]
      rw [hP,← ENNReal.ofReal_mul (show 0≤ginibreCircularWeylWeight x from sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      obtain ⟨θ,hθ,hx⟩ := exists_ginibrePrincipalAngles x
      have hSum : ε≤∑ i : Fin k, (θ i)^2 := by
        have he := (ginibreAngularStepEnergy_principal_bounds θ hθ).2
        rw [hx] at he
        exact le_trans (show ε≤ginibreAngularStepEnergy u from hu) he
      change ginibreCircularWeylWeight x*
        ‖ginibreUnitarySpectralHeat k t (ginibreAngleDiagonalUnitary x)‖≤_
      rw [← hx]
      have h1 := hBound t θ ht (ht₀.trans (min_le_left _ _)) hθ
      have h2 : Real.exp (-(∑ i : Fin k, (θ i)^2)/(4*t))≤Real.exp (-(2*b)/t) := by
        apply Real.exp_le_exp.mpr
        rw [show -(2*b)/t=(-ε)/(4*t) by unfold b; ring]
        exact div_le_div_of_nonneg_right (neg_le_neg hSum) (by positivity)
      refine h1.trans ?_
      rw [show -(k:ℝ)^2/2 = -m by unfold m; ring]
      calc
        _ ≤ C*(t^(-m)*Real.exp (-(2*b)/t)) := by rw [mul_assoc]; gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_left (hAbsorb t ht (ht₀.trans (min_le_right _ _))) hC.le
    · rw [show f u=0 from indicator_of_notMem hu _,mul_zero]
      exact zero_le
  have hD : (1:ℝ≥0∞)≤(k.factorial:ℝ≥0∞) := by exact_mod_cast Nat.factorial_pos k
  calc
    _ ≤ (k.factorial:ℝ≥0∞)⁻¹*∫⁻ _ : Fin k → A, ENNReal.ofReal (C*Real.exp (-b/t))
             ∂Measure.pi (fun _ : Fin k ↦ (AddCircle.haarAddCircle : Measure A)) :=
      mul_le_mul' le_rfl (lintegral_mono hPoint)
    _ ≤ _ := by
      rw [lintegral_const,measure_univ,mul_one]
      exact mul_le_of_le_one_left' (ENNReal.inv_le_one.mpr hD)

end NHBandPoisson
