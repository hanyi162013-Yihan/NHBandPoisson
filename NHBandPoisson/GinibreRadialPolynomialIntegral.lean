module

public import NHBandPoisson.GinibreRadialFieldReplacement
public import NHBandPoisson.GinibreWishartPolynomialIntegrable
public import Mathlib.MeasureTheory.Integral.Pi

/-! Fubini applies the site-monomial replacement to the radial field integrals. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal NNReal BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

universe u v

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ

def ginibreRadialFieldNormalization {I : Type*} [Fintype I] (w : ℝ) (n : ℕ)
    (Ξ : I → M) : ℂ :=
  ∏ i, ((ginibreWishartTiltMass w k n).toReal⁻¹ : ℂ)*Complex.exp (-(w:ℂ)*(Ξ i).trace)

private theorem integral_sum_prod_ginibreRadialTerms {I J : Type*} [Fintype I] [Fintype J]
    (μ : Measure M) [SigmaFinite μ] (c : J → ℂ) (f : J → I → M → ℂ)
    (hf : ∀ j i, Integrable (f j i) μ) :
    (∫ X : I → M, (∑ j, c j*∏ i, f j i (X i)) ∂Measure.pi (fun _ : I ↦ μ)) =
      ∑ j, c j*∏ i, ∫ A, f j i A ∂μ := by
  have h (j : J) (_ : j ∈ Finset.univ) :
      Integrable (fun X : I → M ↦ c j*∏ i, f j i (X i)) (Measure.pi (fun _ : I ↦ μ)) :=
    (Integrable.fintype_prod (fun i ↦ hf j i)).const_mul _
  rw [integral_finsetSum _ h]
  simp_rw [integral_const_mul,integral_fintype_prod_eq_prod]

theorem integral_ginibreTiltedRadialPolynomial_eq_sum {I J : Type*} [Fintype I] [Fintype J]
    (hk : 0 < k) (w : ℝ≥0) (hw : 0 < w) (n p : ℕ)
    (Ξ : I → M) (a : J → I → Fin p → Option (F × F)) (c : J → ℂ) :
    ginibreRadialFieldNormalization (w:ℝ) n Ξ *
      (∫ X : I → M, (∑ j, c j*∏ i, ginibreRadialMonomial (a j i) (X i)) *
          (∏ i, ((X i+Ξ i).det)^n) ∂Measure.pi (fun _ : I ↦ ginibreScaledWishartLaw (w:ℝ) k k)) =
      ∑ j, c j*∏ i, ginibreNormalizedRadialTest (w:ℝ) n (Ξ i) (ginibreRadialMonomial (a j i)) := by
  let μ := ginibreScaledWishartLaw (w:ℝ) k k
  let _ : IsProbabilityMeasure μ := by
    have hM : Measurable (fun A : M ↦ (((w:ℝ)⁻¹):ℝ) • A) := measurable_const_smul _
    exact (Measure.isProbabilityMeasure_map_iff (μ:=complexWishartLaw k k) hM.aemeasurable).mpr inferInstance
  let f (j : J) (i : I) (A : M) := (A+Ξ i).det^n * ginibreRadialMonomial (a j i) A
  have hIntegrable (j : J) (i : I) : Integrable (f j i) μ :=
    integrable_ginibreWishart_tilted_monomial hk w hw n (Ξ i) (a j i)
  have hPointwise (X : I → M) :
      (∑ j, c j*∏ i, ginibreRadialMonomial (a j i) (X i))*(∏ i, ((X i+Ξ i).det)^n) =
        ∑ j, c j*∏ i, f j i (X i) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_assoc,mul_comm (∏ i, ginibreRadialMonomial (a j i) (X i)),← Finset.prod_mul_distrib]
  simp_rw [hPointwise]
  rw [integral_sum_prod_ginibreRadialTerms μ c f hIntegrable,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_left_comm]
  congr 1
  unfold ginibreRadialFieldNormalization
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  unfold ginibreNormalizedRadialTest f
  simp only [Complex.real_smul,Complex.ofReal_inv,mul_assoc,μ]

theorem integral_ginibreShiftedRadialPolynomial_eq_sum {I J : Type*} [Fintype I] [Fintype J]
    (hk : 0 < k) (w : ℝ≥0) (hw : 0 < w) (n p : ℕ)
    (Ξ : I → M) (a : J → I → Fin p → Option (F × F)) (c : J → ℂ) :
    (∫ X : I → M, (∑ j, c j*∏ i, ginibreRadialMonomial (a j i) (X i-Ξ i))
      ∂Measure.pi (fun _ : I ↦ ginibreScaledWishartLaw (w:ℝ) (k+n) k)) =
      ∑ j, c j*∏ i, ∫ A, ginibreRadialMonomial (a j i) (A-Ξ i)
        ∂ginibreScaledWishartLaw (w:ℝ) (k+n) k := by
  let μ := ginibreScaledWishartLaw (w:ℝ) (k+n) k
  let _ : IsProbabilityMeasure μ := by
    have hM : Measurable (fun A : M ↦ (((w:ℝ)⁻¹):ℝ) • A) := measurable_const_smul _
    exact (Measure.isProbabilityMeasure_map_iff
      (μ:=complexWishartLaw (k+n) k) hM.aemeasurable).mpr inferInstance
  exact integral_sum_prod_ginibreRadialTerms μ c _
    (fun j i ↦ integrable_ginibreWishart_shifted_monomial hk (by omega) w hw (Ξ i) (a j i))

theorem exists_norm_ginibreRadialPolynomialIntegralReplacement_le_exp
    (hk : 0 < k) (p : ℕ) {qMax : ℝ} (hqMax₀ : 0 ≤ qMax) (hqMax : qMax < 1) :
    ∃ b > 0, ∃ σ > 0, ∃ D > 0, ∃ K ≥ 1,
      ∀ {I : Type u} {J : Type v} [Fintype I] [Fintype J],
      ∀ (n : ℕ), 4*p ≤ k+n →
      ∀ (q : ℝ), 0 ≤ q → q ≤ qMax → ∀ Ξ : I → M, (∀ i, ‖Ξ i-q • (1:M)‖ ≤ b) →
      ∀ (a : J → I → Fin p → Option (F × F)) (c : J → ℂ),
      let w : ℝ := ((k+n:ℕ):ℝ)
      ‖ginibreRadialFieldNormalization w n Ξ *
        (∫ X : I → M, (∑ j, c j*∏ i, ginibreRadialMonomial (a j i) (X i)) *
          (∏ i, ((X i+Ξ i).det)^n) ∂Measure.pi (fun _ : I ↦ ginibreScaledWishartLaw w k k)) -
        (∫ X : I → M, (∑ j, c j*∏ i, ginibreRadialMonomial (a j i) (X i-Ξ i))
          ∂Measure.pi (fun _ : I ↦ ginibreScaledWishartLaw w (k+n) k))‖ ≤
        (∑ j, ‖c j‖)*(Fintype.card I:ℝ)*K^(Fintype.card I)*(D*Real.exp (-σ*w)) := by
  obtain ⟨b,hb,σ,hσ,D,hD,K,hK,h⟩ :=
    exists_norm_ginibreRadialFieldReplacement_le_exp.{u,v} hk p hqMax₀ hqMax
  refine ⟨b,hb,σ,hσ,D,hD,K,hK,?_⟩
  intro I J _ _ n hp q hq hq' Ξ hΞ a c w
  have hw : 0 < ((k+n:ℕ):ℝ≥0) := Nat.cast_pos.mpr (by omega)
  have hOld := integral_ginibreTiltedRadialPolynomial_eq_sum hk ((k+n:ℕ):ℝ≥0) hw n p Ξ a c
  have hNew := integral_ginibreShiftedRadialPolynomial_eq_sum hk ((k+n:ℕ):ℝ≥0) hw n p Ξ a c
  simp only [NNReal.coe_natCast] at hOld hNew
  rw [hOld,hNew]
  exact h n hp q hq hq' Ξ hΞ a c

end NHBandPoisson
