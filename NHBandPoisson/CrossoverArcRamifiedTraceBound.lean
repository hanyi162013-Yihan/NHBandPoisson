module

public import NHBandPoisson.CrossoverArcBranchIntegrability
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-! The derivative of a weighted root term has an integrable power
bound under the standard root and velocity estimates in a ramified
coordinate. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

theorem norm_fderiv_real_of_complex_hasDerivAt {u : ℂ→ℂ} {s d : ℂ}
    (hu : HasDerivAt u d s) : ‖fderiv ℝ u s‖=‖d‖ := by
  rw [((hu.hasFDerivAt).restrictScalars ℝ).fderiv,ContinuousLinearMap.norm_restrictScalars,
    ContinuousLinearMap.norm_toSpanSingleton]

theorem norm_fderiv_crossoverArc_weighted_root_le
    {u w f : ℂ→ℂ} {s : ℂ}
    (hu : DifferentiableAt ℝ u s) (hw : DifferentiableAt ℝ w s)
    (hf : DifferentiableAt ℝ f (u s)) :
    ‖fderiv ℝ (fun z ↦ w z*f (u z)) s‖≤
      ‖w s‖*(‖fderiv ℝ f (u s)‖*‖fderiv ℝ u s‖)+‖f (u s)‖*‖fderiv ℝ w s‖ := by
  change ‖fderiv ℝ (fun z ↦ w z*(f ∘ u) z) s‖≤_
  rw [fderiv_fun_mul hw (hf.comp s hu),fderiv_comp s hf hu]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
  · exact norm_smul_le _ _

theorem norm_fderiv_crossoverArc_weighted_root_le_dist_power
    {u w f : ℂ→ℂ} {s : ℂ} (hu : DifferentiableAt ℝ u s) (hw : DifferentiableAt ℝ w s)
    (hf : DifferentiableAt ℝ f (u s)) {r C a b c : ℝ} (hr : 0<r) (hr₁ : r≤1) (hC : 0≤C)
    (hw₀ : ‖w s‖≤C*r^(-a)) (hw₁ : ‖fderiv ℝ w s‖≤C*r^(-b))
    (hu₁ : ‖fderiv ℝ u s‖≤C*r^(-c)) (hf₀ : ‖f (u s)‖≤C)
    (hf₁ : ‖fderiv ℝ f (u s)‖≤C) :
    ‖fderiv ℝ (fun z ↦ w z*f (u z)) s‖≤(C^3+C^2)*r^(-max b (a+c)) := by
  have h₀ := norm_fderiv_crossoverArc_weighted_root_le hu hw hf
  have hComb : ‖w s‖*(‖fderiv ℝ f (u s)‖*‖fderiv ℝ u s‖)≤
      (C*r^(-a))*(C*(C*r^(-c))) :=
    mul_le_mul hw₀ (mul_le_mul hf₁ hu₁ (norm_nonneg _) hC) (by positivity) (by positivity)
  have hOther : ‖f (u s)‖*‖fderiv ℝ w s‖≤C*(C*r^(-b)) :=
    mul_le_mul hf₀ hw₁ (norm_nonneg _) hC
  have hP : r^(-a)*r^(-c)=r^(-(a+c)) := by rw [← Real.rpow_add hr,neg_add]
  have hM₁ : r^(-(a+c))≤r^(-max b (a+c)) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr₁ (neg_le_neg (le_max_right _ _))
  have hM₂ : r^(-b)≤r^(-max b (a+c)) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr₁ (neg_le_neg (le_max_left _ _))
  calc
    _ ≤ (C*r^(-a))*(C*(C*r^(-c)))+C*(C*r^(-b)) := h₀.trans (add_le_add hComb hOther)
    _ = C^3*r^(-(a+c))+C^2*r^(-b) := by rw [← hP]; ring
    _ ≤ C^3*r^(-max b (a+c))+C^2*r^(-max b (a+c)) :=
      add_le_add (mul_le_mul_of_nonneg_left hM₁ (by positivity))
        (mul_le_mul_of_nonneg_left hM₂ (by positivity))
    _ = _ := by ring

theorem norm_fderiv_crossoverArc_weighted_root_le_ramified_power
    {u w f : ℂ→ℂ} {s : ℂ} (hu : DifferentiableAt ℝ u s) (hw : DifferentiableAt ℝ w s)
    (hf : DifferentiableAt ℝ f (u s)) {r C m : ℝ} (hr : 0<r) (hr₁ : r≤1)
    (hC : 0≤C) (hm : 1≤m)
    (hw₀ : ‖w s‖≤C*r^(-(1-1/m))) (hw₁ : ‖fderiv ℝ w s‖≤C*r^(-(2-1/m)))
    (hu₁ : ‖fderiv ℝ u s‖≤C*r^(-(1-1/m))) (hf₀ : ‖f (u s)‖≤C)
    (hf₁ : ‖fderiv ℝ f (u s)‖≤C) :
    (2-1/m<2) ∧ ‖fderiv ℝ (fun z ↦ w z*f (u z)) s‖≤(C^3+C^2)*r^(-(2-1/m)) := by
  have hPos : 0<(1:ℝ)/m := one_div_pos.mpr (zero_lt_one.trans_le hm)
  have hMax : max (2-1/m) ((1-1/m)+(1-1/m))=2-1/m := max_eq_left (by linarith)
  refine ⟨by linarith,?_⟩
  simpa only [hMax] using
    norm_fderiv_crossoverArc_weighted_root_le_dist_power hu hw hf hr hr₁ hC hw₀ hw₁ hu₁ hf₀ hf₁

end NHBandPoisson
