module

public import NHBandPoisson.GinibreHeatStepEstimates

/-! Integrating a local Gaussian heat majorant cancels the entire
dimension-dependent singular power of the step time. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

local notation "U[" j "]" => ComplexUnitary (Fin j)
local notation "H[" j "]" => complexUnitaryHaar (Fin j)

theorem exists_ginibreSpectralHeatStep_local_integral_bound (k : ℕ) (hk : 0<k) :
    ∃ ε B : ℝ, 0<ε ∧ 0<B ∧ ∀ t : ℝ, 0<t → t≤1 →
      ∀ f : U[k] → ℝ≥0∞, Measurable f →
        (∀ u v : U[k], f (u*v*u⁻¹)=f v) →
        (∀ u : U[k], ε≤ginibreAngularStepEnergy u → f u=0) →
      ∀ a D : ℝ, 0<a → 0≤D →
        (∀ u : U[k], f u*ginibreHaarAngularStep (1/(2*t)) u ≤
          ENNReal.ofReal D * ginibreHaarAngularStep (a/t) u) →
      (∫⁻ u, f u ∂(H[k]).withDensity (ginibreSpectralHeatKernel k t)) ≤
        ENNReal.ofReal (B*D*a^(-((k:ℝ)^2/2))) := by
  obtain ⟨ε,C,hε,hC,hLoc⟩ := exists_ginibreSpectralHeatStep_local_majorant k
  let e := (k:ℝ)^2/2
  let Q := (20*(k:ℝ)^3)^(k*k)*Real.Gamma (e+1)
  have he : 0≤e := by unfold e; positivity
  have hQ : 0<Q := by
    unfold Q
    have hK : 0<(k:ℝ) := by exact_mod_cast hk
    exact mul_pos (by positivity) (Real.Gamma_pos_of_pos (by linarith))
  refine ⟨ε,C*Q,hε,mul_pos hC hQ,fun t ht ht₁ f hf hFC hfS a D ha hD hTest ↦ ?_⟩
  have hCompare : (∫⁻ u : U[k], f u*ginibreHaarAngularStep (1/(2*t)) u ∂H[k]) ≤
      ENNReal.ofReal D * ∫⁻ u : U[k], ginibreHaarAngularStep (a/t) u ∂H[k] := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono hTest
  have hGaussian := lintegral_ginibreHaarAngularStep_le hk (div_pos ha ht)
  have hE : ((k*k:ℕ):ℝ)/2=e := by unfold e; push_cast; ring
  rw [hE] at hGaussian
  calc
    _ ≤ ENNReal.ofReal (C*t^(-e))*(∫⁻ u : U[k], f u*ginibreHaarAngularStep (1/(2*t)) u ∂H[k]) :=
      hLoc t ht ht₁ f hf hFC hfS
    _ ≤ ENNReal.ofReal (C*t^(-e))*(ENNReal.ofReal D * ENNReal.ofReal (Q*(a/t)^(-e))) :=
      mul_le_mul' le_rfl (hCompare.trans (mul_le_mul' le_rfl hGaussian))
    _ = _ := by
      rw [← ENNReal.ofReal_mul hD,← ENNReal.ofReal_mul (by positivity : 0≤C*t^(-e))]
      congr 1
      rw [Real.div_rpow ha.le ht.le,Real.rpow_neg ht.le,div_inv_eq_mul]
      have hP : 0<t^e := Real.rpow_pos_of_pos ht _
      field_simp
      rfl

end NHBandPoisson
