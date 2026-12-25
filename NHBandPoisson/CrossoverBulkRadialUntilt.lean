module

public import NHBandPoisson.CrossoverSchurWeightedSmallEvents
public import NHBandPoisson.CrossoverBulkPhysicalRadialIntegrability

/-! Removing the radial scalar tilt preserves small exceptional
sets through the inverse Wishart trace moment. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem measure_le_sqrt_tilted_measure_of_inv_moment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    {g : Ω→ℝ≥0∞} (hg : Measurable g)
    (h₀ : ∀ x,g x≠0) (hTop : ∀ x,g x≠⊤)
    {D : Set Ω} (hD : MeasurableSet D) :
    μ D≤((μ.withDensity g) D)^(1/2:ℝ)*(∫⁻ x,(g x)⁻¹ ∂μ)^(1/2:ℝ) := by
  let ν := μ.withDensity g
  let w (x : Ω) := (g x)⁻¹
  have hw : Measurable w := hg.inv
  have he : ν.withDensity w=μ := by
    unfold ν
    rw [← withDensity_mul μ hg hw]
    have hEq : g*w=(1:Ω→ℝ≥0∞) := funext fun x ↦ ENNReal.mul_inv_cancel (h₀ x) (hTop x)
    rw [hEq,withDensity_one]
  have hw₂ : (∫⁻ x,(w x)^2 ∂ν)=∫⁻ x,w x ∂μ := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hg (hw.pow_const 2)]
    apply lintegral_congr
    intro x
    rw [Pi.mul_apply,pow_two,← mul_assoc]
    change g x*(g x)⁻¹*(g x)⁻¹=(g x)⁻¹
    rw [ENNReal.mul_inv_cancel (h₀ x) (hTop x),one_mul]
  have hm : μ D=∫⁻ x in D,w x ∂ν := by rw [← withDensity_apply _ hD,he]
  have h := lintegral_mul_le_of_square_bounds (ν.restrict D) (measurable_const (a := (1:ℝ≥0∞))) hw
    (f:=fun _ ↦ 1) (g:=w) (K:=ν D) (H:=∫⁻ x,w x ∂μ) (by simp)
    ((lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq hw₂)
  simpa only [one_mul,← hm] using h

theorem eventually_crossoverBulkRadial_inv_tilt_moment_le
    (k : ℕ) {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ᶠ n in atTop,δ≤1-‖a n‖^2)
    (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ)) :
    let μ n := Measure.pi (fun _ : Fin (l n+1) ↦ ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1))
    let g (n : ℕ) (R : Fin (l n+1)→Matrix (Fin (k+1)) (Fin (k+1)) ℂ) :=
      ENNReal.ofReal (Real.exp (crossoverBulkShiftedScalarFirstTrace (a n) R).re)
    ∃ H : ℝ≥0∞,H≠⊤ ∧ ∀ᶠ n in atTop,(∫⁻ R,(g n R)⁻¹ ∂μ n)≤H := by
  intro μ g
  have hR : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ) := by
    simpa only [Nat.cast_add,Nat.cast_one] using hRatio
  obtain ⟨hI,hLim⟩ := eventually_integrable_and_tendsto_integral_exp_crossoverBulkShiftedScalarFirstTrace
    (k:=k) hδ hδ₁ a a₀ ha hA hBulk l W hl hW hR (-1)
  let c₀ := (k+1:ℝ)*(crossoverRankOneInfiniteFlatAugmentedInverse a₀ true true 0).re
  let v := Real.exp (τ*(k+1:ℝ)*((-1:ℝ)*c₀)^2/2)
  refine ⟨ENNReal.ofReal (v+1),ENNReal.ofReal_ne_top,?_⟩
  filter_upwards [hI,hLim.eventually_le_const (lt_add_one v)] with n hi hn
  have hEq (R : Fin (l n+1)→Matrix (Fin (k+1)) (Fin (k+1)) ℂ) : (g n R)⁻¹=ENNReal.ofReal
      (Real.exp ((-1:ℝ)*(crossoverBulkShiftedScalarFirstTrace (a n) R).re)) := by
    unfold g
    rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),← Real.exp_neg,neg_one_mul]
  simp_rw [hEq]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ Real.exp_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hn

end NHBandPoisson
