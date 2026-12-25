module

public import NHBandPoisson.GinibreHeatGaussianComparison

/-! Every fixed moment of the heat step distance on the local
chart has the Brownian scaling. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

local notation "U[" j "]" => ComplexUnitary (Fin j)
local notation "H[" j "]" => complexUnitaryHaar (Fin j)

theorem ginibreHeat_rpow_mul_exp_neg_le (j : ℕ) {x : ℝ} (hx : 0≤x) :
    x^((j:ℝ)/2)*Real.exp (-x)≤1+(j.factorial:ℝ) := by
  by_cases h : x≤1
  · have h₁ := Real.rpow_le_one hx h (show 0≤(j:ℝ)/2 by positivity)
    have h₂ : Real.exp (-x)≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
    have he := mul_le_mul h₁ h₂ (Real.exp_nonneg _) zero_le_one
    exact he.trans (by simp)
  · have h₁ : x^((j:ℝ)/2)≤x^j := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (by
        have hn : 0≤(j:ℝ) := Nat.cast_nonneg _
        linarith only [hn])
    have h₂ := Real.pow_div_factorial_le_exp x hx j
    have hF : 0<(j.factorial:ℝ) := by exact_mod_cast j.factorial_pos
    have he := mul_le_mul_of_nonneg_right ((div_le_iff₀ hF).mp h₂) (Real.exp_nonneg (-x))
    rw [mul_right_comm,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at he
    exact ((mul_le_mul_of_nonneg_right h₁ (Real.exp_nonneg _)).trans he).trans (by linarith)

theorem exists_ginibreSpectralHeatStep_clipped_moments_le (k : ℕ) (hk : 0<k) :
    ∃ ε : ℝ, 0<ε ∧ ∀ j : ℕ, ∃ C : ℝ, 0<C ∧ ∀ t : ℝ, 0<t → t≤1 → ∀ δ : ℝ, δ≤ε →
      (∫⁻ u in {u : U[k] | ginibreAngularStepEnergy u<δ},
        ENNReal.ofReal ((ginibreAngularStepEnergy u)^((j:ℝ)/2))
          ∂(H[k]).withDensity (ginibreSpectralHeatKernel k t)) ≤
      ENNReal.ofReal (C*t^((j:ℝ)/2)) := by
  obtain ⟨ε,B,hε,hB,hLocal⟩ := exists_ginibreSpectralHeatStep_local_integral_bound k hk
  refine ⟨ε,hε,fun j ↦ ?_⟩
  let p := (j:ℝ)/2
  let q := (k:ℝ)^2/2
  let a : ℝ := 1/4
  let C := (1+(j.factorial:ℝ))*(4:ℝ)^p
  have ha : 0<a := by norm_num [a]
  have hC : 0<C := by unfold C p; positivity
  refine ⟨B*C*a^(-q),by positivity,fun t ht ht₁ δ hδ ↦ ?_⟩
  let E := ginibreAngularStepEnergy (k:=k)
  let S : Set U[k] := {u | E u<δ}
  let D := C*t^p
  classical
  let f : U[k] → ℝ≥0∞ := S.indicator (fun u ↦ ENNReal.ofReal ((E u)^p))
  have hS : MeasurableSet S := measurableSet_lt measurable_ginibreAngularStepEnergy measurable_const
  have hp : 0≤p := by unfold p; positivity
  have hf : Measurable f := ((Real.continuous_rpow_const hp).measurable.comp
    measurable_ginibreAngularStepEnergy).ennreal_ofReal.indicator hS
  have hFC (u v : U[k]) : f (u*v*u⁻¹)=f v := by
    unfold f Set.indicator
    have h (v : U[k]) : v∈S ↔ ginibreAngularStepEnergy v<δ := Iff.rfl
    simp only [h,E,ginibreAngularStepEnergy_conj]
  have hfS (u : U[k]) (hu : ε≤E u) : f u=0 :=
    indicator_of_notMem (show u∉S from not_lt.mpr (hδ.trans hu)) _
  have hTest (u : U[k]) : f u*ginibreHaarAngularStep (1/(2*t)) u ≤
      ENNReal.ofReal D*ginibreHaarAngularStep (a/t) u := by
    let x := E u/(4*t)
    have hE₀ : 0≤E u := ginibreAngularStepEnergy_nonneg u
    have hx : 0≤x := div_nonneg hE₀ (by positivity)
    have hr : E u = (4*t)*x := by unfold x; field_simp
    have hPow : (E u)^p = (4:ℝ)^p*t^p*x^p := by
      nth_rw 1 [hr]
      rw [Real.mul_rpow (by positivity) hx,Real.mul_rpow (by norm_num : (0:ℝ)≤4) ht.le]
    have hExp : -(1/(2*t))*E u=-x+(-(a/t)*E u) := by unfold x a; ring
    by_cases hu : u∈S
    · rw [show f u=ENNReal.ofReal ((E u)^p) from indicator_of_mem hu _]
      unfold ginibreHaarAngularStep
      change ENNReal.ofReal ((E u)^p)*ENNReal.ofReal (Real.exp (-(1/(2*t))*E u)) ≤
        ENNReal.ofReal D*ENNReal.ofReal (Real.exp (-(a/t)*E u))
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hE₀ _),← ENNReal.ofReal_mul (by positivity : 0≤D)]
      apply ENNReal.ofReal_le_ofReal
      rw [hPow,hExp,Real.exp_add]
      have he := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ginibreHeat_rpow_mul_exp_neg_le j hx)
          (show 0≤(4:ℝ)^p*t^p by positivity)) (Real.exp_nonneg (-(a/t)*E u))
      convert he using 1 <;> dsimp only [D,C,p] <;> ring
    · rw [show f u=0 from indicator_of_notMem hu _,zero_mul]
      exact zero_le
  have h := hLocal t ht ht₁ f hf hFC hfS a D ha (by positivity) hTest
  rw [← lintegral_indicator hS]
  convert h using 2
  unfold D
  ring

theorem exists_ginibreSpectralHeatStep_clipped_moment_le (k : ℕ) (hk : 0<k) (j : ℕ) :
    ∃ ε C : ℝ, 0<ε ∧ 0<C ∧ ∀ t : ℝ, 0<t → t≤1 → ∀ δ : ℝ, δ≤ε →
      (∫⁻ u in {u : U[k] | ginibreAngularStepEnergy u<δ},
        ENNReal.ofReal ((ginibreAngularStepEnergy u)^((j:ℝ)/2))
          ∂(H[k]).withDensity (ginibreSpectralHeatKernel k t)) ≤
      ENNReal.ofReal (C*t^((j:ℝ)/2)) := by
  obtain ⟨ε,hε,h⟩ := exists_ginibreSpectralHeatStep_clipped_moments_le k hk
  obtain ⟨C,hC,hJ⟩ := h j
  exact ⟨ε,C,hε,hC,hJ⟩

end NHBandPoisson
