module

public import NHBandPoisson.BoundedFractionalLp

/-! Changes in a bounded weight times a power of a trace are controlled
by second moments of the two changes and moments of the traces. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem abs_weighted_norm_pow_sub_le (u v : ℂ) (f g : ℝ) (hg : 0≤g) (hg' : g≤1) (k : ℕ) :
    |f*‖u‖^k-g*‖v‖^k| ≤ |f-g| * ‖u‖^k+(k:ℝ)*(‖u-v‖*(max ‖u‖ ‖v‖)^(k-1)) := by
  have hPower : |‖u‖^k-‖v‖^k|≤(k:ℝ)*(‖u-v‖*(max ‖u‖ ‖v‖)^(k-1)) := by
    have h := abs_pow_sub_pow_le (a := ‖u‖) (b := ‖v‖) (n := k)
    rw [abs_of_nonneg (norm_nonneg u),abs_of_nonneg (norm_nonneg v)] at h
    refine h.trans ?_
    calc
      _ ≤ ‖u-v‖*(k:ℝ)*(max ‖u‖ ‖v‖)^(k-1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le u v)
          (Nat.cast_nonneg k)) (by positivity)
      _ = _ := by ring
  rw [show f*‖u‖^k-g*‖v‖^k=(f-g)*‖u‖^k+g*(‖u‖^k-‖v‖^k) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg (norm_nonneg _) _),abs_of_nonneg hg]
  exact add_le_add_right ((mul_le_of_le_one_left (abs_nonneg _) hg').trans hPower) _

theorem lintegral_ofReal_abs_weighted_norm_pow_sub_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (u v : Ω → ℂ) (f g : Ω → ℝ) (k : ℕ)
    (hu : Measurable u) (hv : Measurable v) (hf : Measurable f) (hg : Measurable g)
    (hg₀ : ∀ x, 0≤g x) (hg₁ : ∀ x, g x≤1) :
    (∫⁻ x, ENNReal.ofReal |f x*‖u x‖^k-g x*‖v x‖^k| ∂μ)≤
      (∫⁻ x, ENNReal.ofReal (|f x-g x|^2) ∂μ)^(1/2 : ℝ) *
        (∫⁻ x, ENNReal.ofReal (‖u x‖^(k*2)) ∂μ)^(1/2 : ℝ) +
      (k:ℝ≥0∞) * ((∫⁻ x, ENNReal.ofReal (‖u x-v x‖^2) ∂μ)^(1/2 : ℝ) *
        ((∫⁻ x, ENNReal.ofReal (‖u x‖^((k-1)*2)) ∂μ)+
          (∫⁻ x, ENNReal.ofReal (‖v x‖^((k-1)*2)) ∂μ))^(1/2 : ℝ)) := by
  let E (x : Ω) := |f x-g x|
  let U (x : Ω) := ‖u x‖^k
  let D (x : Ω) := ‖u x-v x‖
  let M (x : Ω) := (max ‖u x‖ ‖v x‖)^(k-1)
  have hE : Measurable E := continuous_abs.measurable.comp (hf.sub hg)
  have hU : Measurable U := hu.norm.pow_const k
  have hD : Measurable D := (hu.sub hv).norm
  have hM : Measurable M := (hu.norm.max hv.norm).pow_const _
  have he (x : Ω) : 0≤E x := abs_nonneg _
  have hU₀ (x : Ω) : 0≤U x := pow_nonneg (norm_nonneg _) _
  have hD₀ (x : Ω) : 0≤D x := norm_nonneg _
  have hM₀ (x : Ω) : 0≤M x := pow_nonneg ((norm_nonneg _).trans (le_max_left ..)) _
  have hM2 : (∫⁻ x, ENNReal.ofReal (M x^2) ∂μ)≤
      (∫⁻ x, ENNReal.ofReal (‖u x‖^((k-1)*2)) ∂μ)+(∫⁻ x, ENNReal.ofReal (‖v x‖^((k-1)*2)) ∂μ) := by
    have hU' : Measurable (fun x ↦ ENNReal.ofReal (‖u x‖^((k-1)*2))) :=
      ENNReal.measurable_ofReal.comp (hu.norm.pow_const _)
    rw [← lintegral_add_left hU']
    apply lintegral_mono
    intro x
    change ENNReal.ofReal (M x^2)≤ENNReal.ofReal (‖u x‖^((k-1)*2))+ENNReal.ofReal (‖v x‖^((k-1)*2))
    have hUn : 0≤‖u x‖^((k-1)*2) := by positivity
    have hVn : 0≤‖v x‖^((k-1)*2) := by positivity
    rw [← ENNReal.ofReal_add hUn hVn]
    apply ENNReal.ofReal_le_ofReal
    unfold M
    rw [← pow_mul]
    rcases le_total ‖u x‖ ‖v x‖ with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left hUn
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right hVn
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (E x*U x)+((k:ℝ≥0∞)*ENNReal.ofReal (D x*M x)) ∂μ := by
      apply lintegral_mono
      intro x
      change ENNReal.ofReal |f x*‖u x‖^k-g x*‖v x‖^k|≤
        ENNReal.ofReal (E x*U x)+((k:ℝ≥0∞)*ENNReal.ofReal (D x*M x))
      rw [← ENNReal.ofReal_natCast k,← ENNReal.ofReal_mul (Nat.cast_nonneg k),
        ← ENNReal.ofReal_add (mul_nonneg (he x) (hU₀ x)) (mul_nonneg (Nat.cast_nonneg k) (mul_nonneg (hD₀ x) (hM₀ x)))]
      exact ENNReal.ofReal_le_ofReal (abs_weighted_norm_pow_sub_le (u x) (v x) (f x) (g x) (hg₀ x) (hg₁ x) k)
    _ = (∫⁻ x, ENNReal.ofReal (E x*U x) ∂μ)+(k:ℝ≥0∞)*(∫⁻ x, ENNReal.ofReal (D x*M x) ∂μ) := by
      have hEU : Measurable (fun x ↦ ENNReal.ofReal (E x*U x)) := ENNReal.measurable_ofReal.comp (hE.mul hU)
      have hDM : Measurable (fun x ↦ ENNReal.ofReal (D x*M x)) := ENNReal.measurable_ofReal.comp (hD.mul hM)
      rw [lintegral_add_left hEU,lintegral_const_mul _ hDM]
    _ ≤ _ := by
      apply add_le_add
      · simpa only [E,U,← pow_mul] using lintegral_ofReal_nonneg_mul_le_root_sq μ E U hE hU he hU₀
      · apply mul_le_mul_right
        exact (lintegral_ofReal_nonneg_mul_le_root_sq μ D M hD hM hD₀ hM₀).trans
          (mul_le_mul_right (ENNReal.rpow_le_rpow hM2 (by norm_num)) _)

end NHBandPoisson
