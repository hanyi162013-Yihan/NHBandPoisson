module

public import NHBandPoisson.PoissonDirectionLaws
public import NHBandPoisson.ComplexTupleVolume
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A homogeneous Gaussian integral can be restricted to a fixed annulus
at the cost of a factor two. We use this for angular small-ball estimates,
including the cofactor tilt in the conditional null-line law. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {m : ℕ}
local notation "V" => (Fin m → ℂ)

def revisedCoreShell (m : ℕ) :=
  {v : Fin m → ℂ | (m:ℝ)/8 ≤ directionTotal v ∧ directionTotal v ≤ 8*(m:ℝ)}

theorem measurable_revisedCoreShell (m : ℕ) : MeasurableSet (revisedCoreShell m) := by
  have ht : Measurable (directionTotal (J:=Fin m)) := by unfold directionTotal; fun_prop
  exact (measurableSet_le measurable_const ht).inter (measurableSet_le ht measurable_const)

theorem revisedCore_pin_density (v : V) :
    directionPinDensity v = ENNReal.ofReal (Real.pi⁻¹ ^ m * Real.exp (-directionTotal v)) := by
  unfold directionPinDensity
  simp_rw [circularGaussianDensity_eq_ofReal (by norm_num : (0:NNReal) < 1/2)]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ circularGaussianDensityReal_nonneg _ _)]
  simp only [circularGaussianDensityReal,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← Real.exp_sum,directionTotal]
  norm_num [show 2*Real.pi*(1/2) = Real.pi by ring,Finset.sum_neg_distrib]

theorem revisedCore_real_total (r : ℝ) (v : V) :
    directionTotal (r • v) = r^2*directionTotal v := by
  simp only [directionTotal,Pi.smul_apply,norm_smul,mul_pow,Finset.mul_sum,Real.norm_eq_abs,sq_abs]

theorem revisedCore_shell_scale (hm : 4 ≤ m) (v : V) (hv : v ∉ revisedCoreShell m) :
    ∃ r ∈ ({2,1/2} : Set ℝ), 4 * directionPinDensity v ≤
      ENNReal.ofReal (r^(2*m)) * directionPinDensity (r • v) := by
  have h₁ : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hl : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hu : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have aux (r : ℝ) (hr : 0 < r)
      (h : 2 * Real.log 2 - directionTotal v ≤
        2*m * Real.log r - r^2*directionTotal v) :
      4 * directionPinDensity v ≤
        ENNReal.ofReal (r^(2*m)) * directionPinDensity (r • v) := by
    rw [revisedCore_pin_density,revisedCore_pin_density,revisedCore_real_total,
      ← show ENNReal.ofReal (4:ℝ) = 4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_left_comm,mul_left_comm (r^(2*m))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by positivity) (by positivity),
      show (4:ℝ) = 2^2 by norm_num,Real.log_pow,Real.log_pow,Real.log_exp,Real.log_exp]
    push_cast
    linarith
  unfold revisedCoreShell at hv
  simp only [Set.mem_ofPred_eq,not_and_or,not_le] at hv
  rcases hv with h|h
  · refine ⟨2,by simp,aux _ (by norm_num) ?_⟩
    nlinarith
  · refine ⟨1/2,by simp,aux _ (by norm_num) ?_⟩
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one]
    nlinarith

theorem revisedCore_cone_shell (hm : 4 ≤ m) (f : V → ℝ≥0∞)
    (hf : Measurable f) (hd : ∀ r : ℝ, 0 < r → ∀ v, f (r • v) = f v) :
    (∫⁻ v, directionPinDensity v * f v) ≤
      2 * ∫⁻ v in revisedCoreShell m, directionPinDensity v * f v ∨
      (∫⁻ v, directionPinDensity v * f v) = ∞ := by
  let g (v : V) := directionPinDensity v * f v
  let u (r : ℝ) (v : V) := ENNReal.ofReal (r^(2*m)) * g (r • v)
  have hg : Measurable g := measurable_directionPinDensity.mul hf
  have hu (r : ℝ) : Measurable (u r) := measurable_const.mul (hg.comp (measurable_const_smul r))
  have he (r : ℝ) (hr : 0 < r) : (∫⁻ v, u r v) = ∫⁻ v, g v := by
    unfold u
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_complexTuple_smul m hr hg,
      ← mul_assoc,← ENNReal.ofReal_mul (by positivity),mul_inv_cancel₀ (by positivity),
      ENNReal.ofReal_one,one_mul]
  let S := revisedCoreShell m
  have h (v : V) : 4 * g v ≤ 4 * S.indicator g v + u 2 v + u (1/2) v := by
    by_cases hv : v ∈ S
    · rw [indicator_of_mem hv]
      exact le_add_right (le_add_right le_rfl)
    · obtain ⟨r,hr,h₀⟩ := revisedCore_shell_scale hm v hv
      have h₁ : 4*g v ≤ u r v := by
        have hr' : 0<r := by
          simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hr
          rcases hr with rfl|rfl <;> norm_num
        unfold u g
        rw [hd r hr',← mul_assoc,← mul_assoc]
        exact mul_le_mul_of_nonneg_right h₀ zero_le
      rcases hr with rfl|hr
      · exact le_add_right (le_add_left h₁)
      · rw [mem_singleton_iff] at hr
        exact le_add_left (hr ▸ h₁ : 4*g v ≤ u (1/2) v)
  have hh := lintegral_mono h (μ:=volume)
  rw [lintegral_const_mul' _ _ (by simp),lintegral_add_right _ (hu _),
    lintegral_add_right _ (hu _),lintegral_const_mul' _ _ (by simp),
    lintegral_indicator (measurable_revisedCoreShell m),he _ (by norm_num),he _ (by norm_num)] at hh
  by_cases hi : (∫⁻ v, g v) = ∞
  · exact Or.inr hi
  left
  let a := ∫⁻ v, g v
  let b := ∫⁻ v in S, g v
  apply (ENNReal.mul_le_mul_iff_right (by norm_num : (2:ℝ≥0∞) ≠ 0) (by simp)).mp
  apply (ENNReal.add_le_add_iff_left (ENNReal.add_ne_top.mpr ⟨hi,hi⟩)).mp
  change a+a+2*a ≤ a+a+2*(2*b)
  calc
    _ = 4*a := by ring
    _ ≤ 4*b+a+a := hh
    _ = _ := by ring

end NHBandPoisson
