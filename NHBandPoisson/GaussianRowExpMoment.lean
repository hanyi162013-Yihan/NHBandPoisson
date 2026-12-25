module

public import NHBandPoisson.GaussianRowWeightStability
public import NHBandPoisson.FractionalProductEnvelope

/-! The Gaussian exponential in the pinned weight has a second-moment
comparison from fractional moments of the coefficient differences. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]

theorem measurable_gaussianRowExpFactor_comp (W : ℕ) (z : ℂ) (a : Ω → J → ℂ)
    (ha : ∀ j, Measurable (fun ω ↦ a ω j)) :
    Measurable (fun ω ↦ gaussianRowExpFactor W z (a ω)) := by
  have hNorm (ω : Ω) : gaussianRowNorm (a ω)=Real.sqrt (∑ j, ‖a ω j‖^2) := by
    rw [← gaussianRowNorm_sq,Real.sqrt_sq (gaussianRowNorm_nonneg _)]
  have hM : Measurable (fun ω ↦ ∑ j, ‖a ω j‖^2) :=
    Finset.measurable_fun_sum _ (fun j _ ↦ (ha j).norm.pow_const (2:ℕ))
  have h : Measurable (fun ω ↦ gaussianRowNorm (a ω)) := by
    simp only [hNorm]
    exact Real.continuous_sqrt.measurable.comp hM
  unfold gaussianRowExpFactor
  exact Real.continuous_exp.measurable.comp ((h.inv.pow_const (2:ℕ)).const_mul _)

theorem gaussianRowExpFactor_pos (W : ℕ) (z : ℂ) (a : J → ℂ) :
    0<gaussianRowExpFactor W z a :=
  Real.exp_pos _

theorem lintegral_gaussianRowExpFactor_sub_sq_le
    (μ : Measure Ω) {W : ℕ} (hW : 0<W) (z : ℂ) (hz : ‖z‖≤1) (a b : Ω → J → ℂ)
    (ha : ∀ j, Measurable (fun ω ↦ a ω j)) (hb : ∀ j, Measurable (fun ω ↦ b ω j))
    (ha₁ : ∀ ω, 1≤gaussianRowNorm (a ω)) (hb₁ : ∀ ω, 1≤gaussianRowNorm (b ω))
    {q : ℝ} (hq : 0<q) (hq' : q≤1) (D : ℝ≥0∞)
    (hD : ∀ j, (∫⁻ ω, scalarSquarePower q (a ω j-b ω j) ∂μ)≤D) :
    (∫⁻ ω, ENNReal.ofReal (|gaussianRowExpFactor W z (a ω)-gaussianRowExpFactor W z (b ω)|^2) ∂μ)≤
      ENNReal.ofReal ((6*(W:ℝ))^2)*(Fintype.card J:ℝ≥0∞)*D := by
  let k := 6*(W:ℝ)
  let f (j : J) (ω : Ω) := scalarSquarePower q (a ω j-b ω j)
  have hf (j : J) : Measurable (f j) := (measurable_scalarSquarePower q).comp ((ha j).sub (hb j))
  have hk : 1≤k := by
    have hw : (1:ℝ)≤W := by exact_mod_cast hW
    unfold k
    linarith
  have hk₀ : 0≤k := zero_le_one.trans hk
  have hkQ : k^(2*q)≤k^2 := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hk
    norm_num
    linarith
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal k^2 * ∑ j, f j ω ∂μ := by
      apply lintegral_mono
      intro ω
      let u := |gaussianRowExpFactor W z (a ω)-gaussianRowExpFactor W z (b ω)|
      let v := gaussianRowNorm (a ω-b ω)
      have hUv : u≤k*v := abs_gaussianRowExpFactor_sub_le W z hz _ _ (ha₁ ω) (hb₁ ω)
      have hu : u≤1 := by
        apply abs_le.mpr
        exact ⟨by linarith [gaussianRowExpFactor_pos W z (a ω),gaussianRowExpFactor_le_one W z (b ω)],
          by linarith [gaussianRowExpFactor_pos W z (b ω),gaussianRowExpFactor_le_one W z (a ω)]⟩
      have hu₀ : 0≤u := abs_nonneg _
      have hv : 0≤v := gaussianRowNorm_nonneg _
      have hQ : u^2≤(k*v)^(2*q) := by
        calc
          _ ≤ u^(2*q) := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_ge' hu₀ hu (by positivity) (by norm_num; linarith)
          _ ≤ _ := Real.rpow_le_rpow hu₀ hUv (by positivity)
      have hS : v^(2*q)≤∑ j, (‖a ω j-b ω j‖^2)^q := by
        have he : v^(2*q)=(v^2)^q := Real.rpow_natCast_mul hv 2 q
        rw [he,show v^2=∑ j, ‖a ω j-b ω j‖^2 from gaussianRowNorm_sq (a ω-b ω)]
        exact real_finset_sum_rpow_le Finset.univ _ (fun _ _ ↦ sq_nonneg _) hq hq'
      change ENNReal.ofReal (u^2)≤(ENNReal.ofReal k)^2 * ∑ j, f j ω
      rw [← ENNReal.ofReal_pow hk₀]
      have hE : (∑ j, f j ω)=ENNReal.ofReal (∑ j, (‖a ω j-b ω j‖^2)^q) := by
        unfold f scalarSquarePower
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (sq_nonneg _) _)]
      rw [hE,← ENNReal.ofReal_mul (sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      refine hQ.trans ?_
      rw [Real.mul_rpow hk₀ hv]
      exact mul_le_mul hkQ hS (Real.rpow_nonneg hv _) (sq_nonneg _)
    _ = (ENNReal.ofReal k)^2*(∑ j, ∫⁻ ω, f j ω ∂μ) := by
      rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ (fun j _ ↦ hf j)),
        lintegral_finsetSum Finset.univ (fun j _ ↦ hf j)]
    _ ≤ _ := by
      rw [ENNReal.ofReal_pow hk₀,mul_assoc]
      apply mul_le_mul_right
      refine (Finset.sum_le_sum (fun j _ ↦ hD j)).trans_eq ?_
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end NHBandPoisson
