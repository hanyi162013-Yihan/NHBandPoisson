module

public import NHBandPoisson.GinibreHeatGaussianComparison
public import NHBandPoisson.GinibreQuarticStepMoment

/-! The truncated quartic exponential has expectation one plus a
quantity of order the heat step time. The coefficient is arbitrary. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

local notation "U[" j "]" => ComplexUnitary (Fin j)
local notation "H[" j "]" => complexUnitaryHaar (Fin j)

theorem exists_ginibreHeatStepQuartic_integral_sub_one_le
    (k : ℕ) (hk : 0<k) (B : ℝ) (hB : 0<B) :
    ∃ t₀ ε C : ℝ, 0<t₀ ∧ 0<ε ∧ 0<C ∧ ∀ t : ℝ, 0<t → t≤t₀ →
      (∫⁻ u : U[k], ENNReal.ofReal (Real.exp (ginibreQuarticStepExponent (k:=k) t⁻¹ B ε u)-1)
        ∂(H[k]).withDensity (ginibreSpectralHeatKernel k t))≤ENNReal.ofReal (C*t) := by
  obtain ⟨δ,A,hδ,hA,hLocal⟩ := exists_ginibreSpectralHeatStep_local_integral_bound k hk
  let ε := min (δ/2) (8*B)⁻¹
  let T := min 1 (8*B)⁻¹
  let e := (k:ℝ)^2/2
  let a : ℝ := 1/8
  let D := B*(2/a^2+1/a)
  have ha : 0<a := by norm_num [a]
  have hD : 0<D := by unfold D; positivity
  refine ⟨T,ε,A*D*a^(-e),lt_min zero_lt_one (by positivity),lt_min (half_pos hδ) (by positivity),
    by positivity,fun t ht htT ↦ ?_⟩
  let f (u : U[k]) := ENNReal.ofReal (Real.exp (ginibreQuarticStepExponent (k:=k) t⁻¹ B ε u)-1)
  have hf : Measurable f := ((Real.continuous_exp.measurable.comp
    (measurable_ginibreQuarticStepExponent (k:=k) t⁻¹ B ε)).sub measurable_const).ennreal_ofReal
  have hFC (u v : U[k]) : f (u*v*u⁻¹)=f v := by
    unfold f ginibreQuarticStepExponent
    rw [ginibreAngularStepEnergy_conj]
  have hfS (u : U[k]) (hu : δ≤ginibreAngularStepEnergy u) : f u=0 := by
    have h : ε<ginibreAngularStepEnergy u :=
      (min_le_left (δ/2) (8*B)⁻¹).trans_lt ((half_lt_self hδ).trans_le hu)
    simp [f,ginibreQuarticStepExponent,not_le.mpr h]
  have hTest (u : U[k]) : f u*ginibreHaarAngularStep (1/(2*t)) u ≤
      ENNReal.ofReal (D*t)*ginibreHaarAngularStep (a/t) u := by
    let S := ginibreAngularStepEnergy u
    by_cases hu : S≤ε
    · have hS : 0≤S := ginibreAngularStepEnergy_nonneg u
      have hEq : ginibreQuarticStepExponent (k:=k) t⁻¹ B ε u=B*(t⁻¹*S^2+S) := ite_eq_left hu
      have hS' : B*S≤(1/2:ℝ)/4 := by
        have hh : S≤1/(8*B) := by
          simpa only [one_div] using hu.trans (min_le_right (δ/2) (8*B)⁻¹)
        have h := (le_div_iff₀ (show 0<8*B by positivity)).mp hh
        linarith
      have hW : B≤t⁻¹*(1/2:ℝ)/4 := by
        have hh : t≤1/(8*B) := by
          simpa only [one_div] using htT.trans (min_le_right (1:ℝ) (8*B)⁻¹)
        have h := (le_div_iff₀ (show 0<8*B by positivity)).mp hh
        rw [show t⁻¹*(1/2:ℝ)/4 = (1/8)/t by ring]
        exact (le_div_iff₀ ht).mpr (by linarith)
      have he := ginibre_exp_quartic_error_mul_gaussian_le (c:=1/2) (C:=B) (W:=t⁻¹)
        (S:=S) (by norm_num) hB (inv_pos.mpr ht) hS hS' hW
      have hf₀ : 0≤Real.exp (ginibreQuarticStepExponent (k:=k) t⁻¹ B ε u)-1 :=
        sub_nonneg.mpr ((Real.one_le_exp_iff).mpr (ginibreQuarticStepExponent_nonneg _ _ _ (inv_nonneg.mpr ht.le) hB.le u))
      unfold f ginibreHaarAngularStep
      rw [← ENNReal.ofReal_mul hf₀,← ENNReal.ofReal_mul (by positivity : 0≤D*t),hEq]
      apply ENNReal.ofReal_le_ofReal
      have hLeft : -(1/(2*t))*ginibreAngularStepEnergy u = -(1/2*t⁻¹*S) := by
        change -(1/(2*t))*S = _
        ring
      have hRight : -(a/t)*ginibreAngularStepEnergy u = -(1/2/4*t⁻¹*S) := by
        change -(a/t)*S = _
        unfold a
        ring
      have hCoeff : D*t=B/t⁻¹*(2/(1/2/4)^2+1/(1/2/4)) := by
        dsimp only [D,a]
        rw [div_inv_eq_mul]
        ring
      rw [hLeft,hRight,hCoeff]
      exact he
    · simp [f,ginibreQuarticStepExponent,show ¬ginibreAngularStepEnergy u≤ε from hu]
  have h := hLocal t ht (htT.trans (min_le_left _ _)) f hf hFC hfS a (D*t) ha (by positivity) hTest
  convert h using 2
  ring

end NHBandPoisson
