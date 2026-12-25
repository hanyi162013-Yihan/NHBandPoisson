module

public import NHBandPoisson.CrossoverRankOneRadialMoments
public import NHBandPoisson.RankOneDetMultiAffine
public import Mathlib.MeasureTheory.Integral.Pi

/-! Exact integration of all independent scalar radials in the
rank-one Schur determinant, with complex ordinary weights. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private theorem weightedRankOneDet_eq_sum {Ω : Type*} (A : Matrix I I ℂ) (u v : J → I → ℂ)
    (w r : J → Ω → ℂ) (c : Finset J → Matrix I I ℂ → ℂ)
    (hc : ∀ z : J → ℂ,
      (A+∑ j ∈ (Finset.univ : Finset J), z j • Matrix.vecMulVec (u j) (v j)).det =
        ∑ k ∈ (Finset.univ : Finset J).powerset, (∏ j ∈ k, z j)*c k A)
    (x : J → Ω) :
    (∏ j, w j (x j))*(A+∑ j, r j (x j) • Matrix.vecMulVec (u j) (v j)).det =
      ∑ k ∈ (Finset.univ : Finset J).powerset,
        (∏ j, w j (x j)*(if j∈k then r j (x j) else 1))*c k A := by
  rw [hc (fun j ↦ r j (x j)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.prod_mul_distrib,Finset.prod_ite_mem_eq,mul_assoc]

private theorem integrable_weightedRankOneFactors {Ω : Type*} [MeasurableSpace Ω]
    (μ : J → Measure Ω) (w r : J → Ω → ℂ)
    (hw : ∀ j, Integrable (w j) (μ j))
    (hr : ∀ j, Integrable (fun x ↦ w j x*r j x) (μ j)) (k : Finset J) (j : J) :
    Integrable (fun x ↦ w j x*(if j∈k then r j x else 1)) (μ j) := by
  by_cases h : j∈k
  · simpa only [ite_eq_left h] using hr j
  · simpa only [ite_eq_right h,mul_one] using hw j

theorem integrable_weightedRankOneDet {Ω : Type*} [MeasurableSpace Ω] (μ : J → Measure Ω)
    [∀ j, SigmaFinite (μ j)] (A : Matrix I I ℂ) (u v : J → I → ℂ)
    (w r : J → Ω → ℂ) (hw : ∀ j, Integrable (w j) (μ j))
    (hr : ∀ j, Integrable (fun x ↦ w j x*r j x) (μ j)) :
    Integrable (fun x : J → Ω ↦
      (∏ j, w j (x j))*(A+∑ j, r j (x j) • Matrix.vecMulVec (u j) (v j)).det) (Measure.pi μ) := by
  obtain ⟨c,hc⟩ := exists_det_rankOne_multiaffine u v (Finset.univ : Finset J)
  simp only [weightedRankOneDet_eq_sum A u v w r c (hc A)]
  exact integrable_finsetSum _ (fun k _ ↦
    (Integrable.fintype_prod (integrable_weightedRankOneFactors μ w r hw hr k)).mul_const _)

theorem integral_weightedRankOneDet_eq_mean {Ω : Type*} [MeasurableSpace Ω] (μ : J → Measure Ω)
    [∀ j, SigmaFinite (μ j)] (A : Matrix I I ℂ) (u v : J → I → ℂ)
    (w r : J → Ω → ℂ)
    (hw : ∀ j, Integrable (w j) (μ j))
    (hr : ∀ j, Integrable (fun x ↦ w j x*r j x) (μ j))
    (h₀ : ∀ j, (∫ x, w j x ∂μ j)≠0) :
    (∫ x : J → Ω, (∏ j, w j (x j))*(A+∑ j, r j (x j) • Matrix.vecMulVec (u j) (v j)).det
      ∂Measure.pi μ)=
      (∏ j, ∫ x, w j x ∂μ j)*
        (A+∑ j, ((∫ x, w j x*r j x ∂μ j)/(∫ x, w j x ∂μ j)) • Matrix.vecMulVec (u j) (v j)).det := by
  obtain ⟨c,hc⟩ := exists_det_rankOne_multiaffine u v (Finset.univ : Finset J)
  let m₀ (j : J) := ∫ x, w j x ∂μ j
  let m₁ (j : J) := ∫ x, w j x*r j x ∂μ j
  let f (k : Finset J) (j : J) (x : Ω) := w j x*(if j∈k then r j x else 1)
  have hF (k : Finset J) (j : J) : Integrable (f k j) (μ j) :=
    integrable_weightedRankOneFactors μ w r hw hr k j
  have hM (k : Finset J) (j : J) :
      (∫ x, f k j x ∂μ j)=m₀ j*(if j∈k then m₁ j/m₀ j else 1) := by
    by_cases h : j∈k
    · simp only [f,ite_eq_left h]
      exact (mul_div_cancel₀ _ (h₀ j)).symm
    · simp only [f,ite_eq_right h,mul_one,m₀]
  have hExp (x : J → Ω) :
      (∏ j, w j (x j))*(A+∑ j, r j (x j) • Matrix.vecMulVec (u j) (v j)).det=
        ∑ k∈(Finset.univ : Finset J).powerset, (∏ j, f k j (x j))*c k A := by
    exact weightedRankOneDet_eq_sum A u v w r c (hc A) x
  simp_rw [hExp]
  rw [integral_finsetSum _ (fun k _ ↦ (Integrable.fintype_prod (hF k)).mul_const _),
    hc A (fun j ↦ m₁ j/m₀ j),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_mul_const,integral_fintype_prod_eq_prod]
  simp only [hM,Finset.prod_mul_distrib,Finset.prod_ite_mem_eq,mul_assoc,m₀,m₁]

theorem integral_crossoverRankOneRadials_eq_mean (A : Matrix I I ℂ) (u v : J → I → ℂ)
    (n : ℕ) (W : ℝ) (q : ℂ) (T : J → ℂ)
    (h₀ : ∀ j, crossoverRankOneRadialMoment n 0 W q (T j)≠0) :
    (∫ x : J → ℝ, (∏ j, (q+T j*(x j/W:ℝ))^n)*
      (A+∑ j, ((x j/W:ℝ):ℂ) • Matrix.vecMulVec (u j) (v j)).det ∂Measure.pi (fun _ ↦ expMeasure 1))=
      (∏ j, crossoverRankOneRadialMoment n 0 W q (T j))*
        (A+∑ j, (crossoverRankOneRadialMoment n 1 W q (T j)/crossoverRankOneRadialMoment n 0 W q (T j)) •
          Matrix.vecMulVec (u j) (v j)).det := by
  have hExp : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  simpa only [crossoverRankOneRadialMoment,pow_zero,pow_one,mul_one] using
    integral_weightedRankOneDet_eq_mean (fun _ ↦ expMeasure 1) A u v (fun j x ↦ (q+T j*(x/W:ℝ))^n)
      (fun _ (x : ℝ) ↦ ((x/W:ℝ):ℂ))
      (fun j ↦ by simpa only [pow_zero,mul_one] using integrable_crossoverRankOneRadialMoment n 0 W q (T j))
      (fun j ↦ by simpa only [pow_one] using integrable_crossoverRankOneRadialMoment n 1 W q (T j))
      (fun j ↦ by simpa only [crossoverRankOneRadialMoment,pow_zero,mul_one] using h₀ j)

end NHBandPoisson
