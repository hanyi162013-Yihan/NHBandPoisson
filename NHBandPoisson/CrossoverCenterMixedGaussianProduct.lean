module

public import NHBandPoisson.CrossoverCenterMixedGaussianLag
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Conditional mixed-lag estimates integrate over an independent
compact law whose increment energy has bounded expectation. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J]

set_option maxHeartbeats 5600000 in
theorem integral_sq_crossoverCenterMixedGaussianLag_prod_le
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (a : I → ℝ) (p : I → Equiv.Perm J) (W : ℝ) (hW : 0<W)
    (y : Ω → J → ℝ) (hy : Measurable y)
    (hI : Integrable (fun ω ↦ ∑ j, (y ω j)^2) ν) :
    let γ := Measure.pi (fun _ : J ↦ gaussianReal 0 1)
    let Q (x : Ω × (J → ℝ)) := crossoverCenterMixedGaussianLag a p W x.2 (y x.1)
    Integrable (fun x ↦ (Q x)^2) (ν.prod γ) ∧
      (∫ x, (Q x)^2 ∂ν.prod γ) ≤ (∑ i, |a i|)^2*(∫ ω, ∑ j, (y ω j)^2 ∂ν)/W := by
  intro γ Q
  let c := (∑ i, |a i|)^2/W
  let U ω := ∑ j, (y ω j)^2
  have hMeas : Measurable Q := by
    unfold Q crossoverCenterMixedGaussianLag
    fun_prop
  have hQ (ω : Ω) : (∫⁻ x : J → ℝ, ENNReal.ofReal ((Q (ω,x))^2) ∂γ)≤ENNReal.ofReal (c*U ω) := by
    obtain ⟨hI,hB⟩ := integral_sq_crossoverCenterMixedGaussianLag_le a p W hW (y ω)
    have hPos : ∀ᵐ x ∂γ, 0≤(Q (ω,x))^2 := ae_of_all _ (fun x ↦ sq_nonneg (Q (ω,x)))
    have hI' : Integrable (fun x ↦ (Q (ω,x))^2) γ := hI
    rw [← ofReal_integral_eq_lintegral_ofReal hI' hPos]
    apply ENNReal.ofReal_le_ofReal
    exact hB.trans_eq (by unfold c U; ring)
  have hL : (∫⁻ x, ENNReal.ofReal ((Q x)^2) ∂ν.prod γ) ≤
      ENNReal.ofReal (c*∫ ω, U ω ∂ν) := by
    rw [lintegral_prod _ ((hMeas.pow_const 2).ennreal_ofReal).aemeasurable]
    refine (lintegral_mono hQ).trans_eq ?_
    have hC : 0≤c := div_nonneg (sq_nonneg _) hW.le
    rw [← ofReal_integral_eq_lintegral_ofReal (hI.const_mul c)
      (ae_of_all _ fun ω ↦ mul_nonneg hC (Finset.sum_nonneg fun j _ ↦ sq_nonneg (y ω j)))]
    rw [integral_const_mul]
  have hNonneg : ∀ᵐ x ∂ν.prod γ, 0≤(Q x)^2 := ae_of_all _ (fun x ↦ sq_nonneg (Q x))
  have hInt : Integrable (fun x ↦ (Q x)^2) (ν.prod γ) :=
    ⟨(hMeas.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hNonneg).mpr (hL.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hInt,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hNonneg] at hL
  have hE : 0 ≤ c*∫ ω, U ω ∂ν := by
    refine mul_nonneg (by unfold c; positivity) (integral_nonneg ?_)
    intro ω
    unfold U
    positivity
  exact ((ENNReal.ofReal_le_ofReal_iff hE).mp hL).trans_eq (by unfold c U; ring)

set_option maxHeartbeats 4800000 in
theorem tendsto_measureReal_crossoverCenterMixedGaussianLag_abs_gt
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {I J : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    (ν : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (ν n)]
    (a : ∀ n, I n → ℝ) (p : ∀ n, I n → Equiv.Perm (J n))
    (W : ℕ → ℝ) (hW : Tendsto W atTop atTop)
    (y : ∀ n, Ω n → J n → ℝ) (hy : ∀ n, Measurable (y n))
    {A B : ℝ}
    (hCoeff : ∀ᶠ n in atTop, (∑ i, |a n i|)≤A)
    (hEnergy : ∀ᶠ n in atTop, Integrable (fun ω ↦ ∑ j, (y n ω j)^2) (ν n) ∧
      (∫ ω, ∑ j, (y n ω j)^2 ∂ν n)≤B)
    {ε : ℝ} (hε : 0<ε) :
    let γ n := Measure.pi (fun _ : J n ↦ gaussianReal 0 1)
    Tendsto (fun n ↦ ((ν n).prod (γ n)).real
      {x | ε < |crossoverCenterMixedGaussianLag (a n) (p n) (W n) x.2 (y n x.1)|})
      atTop (𝓝 0) := by
  intro γ
  let U n (x : Ω n × (J n→ℝ)) := crossoverCenterMixedGaussianLag (a n) (p n) (W n) x.2 (y n x.1)
  have hLimit : Tendsto (fun n ↦ (A^2*B/ε^2)*(W n)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using (tendsto_inv_atTop_zero.comp hW).const_mul (A^2*B/ε^2)
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hLimit
  filter_upwards [hCoeff, hEnergy, hW.eventually_gt_atTop 0] with n ha hn hw
  obtain ⟨hI,hVar⟩ := integral_sq_crossoverCenterMixedGaussianLag_prod_le
    (ν n) (a n) (p n) (W n) hw (y n) (hy n) hn.1
  have hSub : {x : Ω n × (J n→ℝ) | ε < |U n x|} ⊆ {x | ε^2≤(U n x)^2} := by
    intro x hx
    change ε < |U n x| at hx
    change ε^2≤(U n x)^2
    exact (pow_le_pow_left₀ hε.le hx.le 2).trans_eq (sq_abs _)
  have he : 0<ε^2 := sq_pos_of_pos hε
  have hMark := mul_meas_ge_le_integral_of_nonneg (μ:=(ν n).prod (γ n))
    (ae_of_all _ fun x ↦ sq_nonneg (U n x)) hI (ε^2)
  have hy₀ : 0≤∫ ω, ∑ j, (y n ω j)^2 ∂ν n :=
    integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hVar' : (∫ x, (U n x)^2 ∂(ν n).prod (γ n)) ≤ A^2*B/W n :=
    hVar.trans (div_le_div_of_nonneg_right (mul_le_mul
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ha 2)
      hn.2 hy₀ (sq_nonneg A)) hw.le)
  change ((ν n).prod (γ n)).real {x | ε < |U n x|} ≤ (A^2*B/ε^2)*(W n)⁻¹
  calc
    _ ≤ (A^2*B/W n)/ε^2 := by
      apply (le_div_iff₀ he).mpr
      have h := (mul_le_mul_of_nonneg_left (measureReal_mono hSub) he.le).trans (hMark.trans hVar')
      rwa [mul_comm] at h
    _ = _ := by ring

end NHBandPoisson
