module

public import NHBandPoisson.SquareMomentComparison

/-! A lower second moment for mass increments transfers to square-root
increments when fourth moments and on-site second moments are controlled. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

theorem two_mul_integral_sub_sq_le_sqrt_sub_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (hPos : ∀ᵐ x ∂μ, 0 ≤ X x ∧ 0 ≤ Y x)
    (hFourth : Integrable (fun x ↦ (Y x-X x)^4) μ)
    (hSum : Integrable (fun x ↦ (X x+Y x)^2) μ)
    (hRoot : Integrable (fun x ↦ (Real.sqrt (Y x)-Real.sqrt (X x))^2) μ)
    (δ : ℝ) :
    2*δ*(∫ x, (Y x-X x)^2 ∂μ) ≤
      (∫ x, (Real.sqrt (Y x)-Real.sqrt (X x))^2 ∂μ)+
        2*δ^2*Real.sqrt (∫ x, (Y x-X x)^4 ∂μ)*Real.sqrt (∫ x, (X x+Y x)^2 ∂μ) := by
  let D (x : Ω) := Y x-X x
  let R (x : Ω) := Real.sqrt (Y x)-Real.sqrt (X x)
  let S (x : Ω) := X x+Y x
  let F (x : Ω) := (D x)^2
  have hF₀ (x : Ω) : 0 ≤ F x := sq_nonneg _
  have hF : MemLp F 2 μ := by
    apply (memLp_two_iff_integrable_sq (((hY.sub hX).pow_const 2).aestronglyMeasurable)).mpr
    change Integrable (fun x ↦ ((Y x-X x)^2)^2) μ
    simpa only [← pow_mul] using hFourth
  have hS : MemLp S 2 μ := (memLp_two_iff_integrable_sq (hX.add hY).aestronglyMeasurable).mpr hSum
  have hProduct : Integrable (fun x ↦ F x*S x) μ := hF.integrable_mul hS
  have hFI : Integrable F μ := hF.integrable (by norm_num)
  have hProducts : (∫ x, F x*S x ∂μ) ≤ Real.sqrt (∫ x, (D x)^4 ∂μ)*
      Real.sqrt (∫ x, (S x)^2 ∂μ) := by
    have h := integral_mul_norm_le_sqrt_integral_sq hF hS
    refine (integral_mono_ae hProduct ((hF.norm).integrable_mul hS.norm) ?_).trans ?_
    · filter_upwards [hPos] with x hx
      change F x*S x ≤ ‖F x‖*‖S x‖
      rw [Real.norm_of_nonneg (hF₀ _),Real.norm_of_nonneg (add_nonneg hx.1 hx.2)]
    · change (∫ x, ‖F x‖*‖S x‖ ∂μ) ≤ _
      simpa only [F,← pow_mul] using h
  have hLe : ∀ᵐ x ∂μ, (2*δ)*F x ≤ (R x)^2+(2*δ^2)*(F x*S x) := by
    filter_upwards [hPos] with x hx
    let U := Real.sqrt (Y x)+Real.sqrt (X x)
    have hEq : R x*U = D x := by
      dsimp [R,U,D]
      nlinarith only [Real.sq_sqrt hx.1,Real.sq_sqrt hx.2]
    have hSq : U^2 ≤ 2*S x := by
      dsimp [U,S]
      nlinarith only [Real.sq_sqrt hx.1,Real.sq_sqrt hx.2,sq_nonneg (R x)]
    have hJ := sq_nonneg (R x-δ*D x*U)
    have hP := mul_le_mul_of_nonneg_left hSq (mul_nonneg (sq_nonneg δ) (hF₀ x))
    have hCross : R x*δ*D x*U = δ*F x := by
      calc
        _ = δ*D x*(R x*U) := by ring
        _ = _ := by rw [hEq]; simp only [F]; ring
    change (2*δ)*F x ≤ (R x)^2+(2*δ^2)*(F x*S x)
    unfold F at hP ⊢
    nlinarith only [hJ,hP,hCross]
  have hI := integral_mono_ae (hFI.const_mul (2*δ)) (hRoot.add (hProduct.const_mul (2*δ^2))) hLe
  change (∫ x, (2*δ)*F x ∂μ) ≤ ∫ x, (R x)^2+(2*δ^2)*(F x*S x) ∂μ at hI
  rw [integral_const_mul,integral_add hRoot (hProduct.const_mul _),integral_const_mul] at hI
  refine hI.trans ?_
  change _ ≤ (∫ x, (R x)^2 ∂μ)+_
  refine add_le_add le_rfl ?_
  have h := mul_le_mul_of_nonneg_left hProducts (by positivity : 0 ≤ 2*δ^2)
  exact h.trans_eq (by dsimp [D,S]; ring)

end NHBandPoisson
