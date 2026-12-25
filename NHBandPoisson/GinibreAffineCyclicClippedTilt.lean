module

public import NHBandPoisson.GinibreCyclicClippedTilt

/-! Uniform clipped cubic tilt estimates for an affine family of local actions. -/

@[expose] public noncomputable section

open Asymptotics MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace NHBandPoisson

variable {K : Type*} [Fintype K] [DecidableEq K]
local notation "E" => EuclideanSpace ℝ (Fin 2 × K)

theorem exists_ginibreAffineAdjacentClippedCubicTiltOn_bounds
    (f : ℝ → E → ℝ) (hAffine : ∀ q x, f q x = (1-q)*f 0 x+q*f 1 x)
    (hDiff₀ : ContDiffAt ℝ ⊤ (f 0) 0) (hDiff₁ : ContDiffAt ℝ ⊤ (f 1) 0)
    (hO₀ : f 0 =O[𝓝 (0:E)] (fun x ↦ ‖x‖^3))
    (hO₁ : f 1 =O[𝓝 (0:E)] (fun x ↦ ‖x‖^3)) (B : ℝ) :
    ∃ δ C : ℝ, 0<δ ∧ 0<C ∧
      ∀ {J : Type*} [Fintype J] [DecidableEq J] {v : ℝ≥0} {S : Matrix (J × K) (J × K) ℝ},
        0<v → S.PosSemidef → ((v:ℝ) • (1:Matrix (J × K) (J × K) ℝ)-S).PosSemidef →
        ∀ (I : Finset J) (e : Equiv.Perm J), (∀ i, e.symm i≠i) → ∀ {T : ℝ}, 0<T → T≤δ →
        ∀ {q : ℝ}, 0≤q → q≤1 → ∀ t : ℝ, (v:ℝ)*|t|≤B →
        let μ := multivariateGaussian (0:EuclideanSpace ℝ (J × K)) S
        let F := ginibreAdjacentSumOn I e (f q ∘ ginibreEuclideanClip T)
        let a := C*|t| *(v:ℝ)^2*Fintype.card J
        Integrable (fun x ↦ Real.exp (t*F x)) μ ∧
          Real.exp (-a) ≤ (∫ x, Real.exp (t*F x) ∂μ) ∧
          (∫ x, Real.exp (t*F x) ∂μ) ≤ Real.exp a := by
  obtain ⟨δ₀,C₀,hδ₀,hC₀,hZero⟩ := exists_ginibreAdjacentClippedCubicTiltOn_bounds hDiff₀ hO₀ B
  obtain ⟨δ₁,C₁,hδ₁,hC₁,hOne⟩ := exists_ginibreAdjacentClippedCubicTiltOn_bounds hDiff₁ hO₁ B
  let C := max C₀ C₁
  refine ⟨min δ₀ δ₁,C,lt_min hδ₀ hδ₁,hC₀.trans_le (le_max_left _ _),?_⟩
  intro J _ _ v S hv hS hCov I e he T hT hδ q hq hq' t ht μ F a
  let V := EuclideanSpace ℝ (J × K)
  let F₀ := ginibreAdjacentSumOn I e (f 0 ∘ ginibreEuclideanClip T)
  let F₁ := ginibreAdjacentSumOn I e (f 1 ∘ ginibreEuclideanClip T)
  have hF (x : V) : F x=(1-q)*F₀ x+q*F₁ x := by
    unfold F F₀ F₁ ginibreAdjacentSumOn
    simp only [Function.comp_apply,hAffine q,Finset.sum_add_distrib,
      Finset.mul_sum]
  have hUpper (s : ℝ) (hs : (v:ℝ)*|s|≤B) :
      let a' := C*|s| *(v:ℝ)^2*Fintype.card J
      Integrable (fun x : V ↦ Real.exp (s*F x)) μ ∧
        (∫ x, Real.exp (s*F x) ∂μ)≤Real.exp a' := by
    intro a'
    have h₀ := hZero hv hS hCov I e he hT (hδ.trans (min_le_left _ _)) s hs
    have h₁ := hOne hv hS hCov I e he hT (hδ.trans (min_le_right _ _)) s hs
    let G (x : V) := (1-q)*Real.exp (s*F₀ x)+q*Real.exp (s*F₁ x)
    have hG : Integrable G μ := (h₀.1.const_mul _).add (h₁.1.const_mul _)
    have hDom (x : V) : Real.exp (s*F x)≤G x := by
      rw [hF,show s*((1-q)*F₀ x+q*F₁ x)=(1-q)*(s*F₀ x)+q*(s*F₁ x) by ring]
      simpa only [smul_eq_mul] using convexOn_exp.2 (mem_univ (s*F₀ x))
        (mem_univ (s*F₁ x)) (sub_nonneg.mpr hq') hq (by ring : 1-q+q=1)
    have hE (H : V → ℝ) (hI : Integrable (fun x ↦ Real.exp (s*H x)) μ) :
        AEMeasurable (fun x ↦ s*H x) μ := by
      simpa only [Function.comp_def,Real.log_exp] using Real.measurable_log.comp_aemeasurable hI.aemeasurable
    have hM : AEMeasurable (fun x : V ↦ s*F x) μ := by
      simp_rw [hF, mul_add, mul_left_comm s]
      exact ((hE F₀ h₀.1).const_mul (1-q)).add ((hE F₁ h₁.1).const_mul q)
    have hInt : Integrable (fun x : V ↦ Real.exp (s*F x)) μ := hG.mono'
      (Real.continuous_exp.measurable.comp_aemeasurable hM).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hDom x)
    refine ⟨hInt,(integral_mono hInt hG hDom).trans ?_⟩
    have hScale {D : ℝ} (hD : D≤C) : D*|s| *(v:ℝ)^2*Fintype.card J≤a' := by
      unfold a'
      gcongr
    unfold G
    rw [integral_add (h₀.1.const_mul _) (h₁.1.const_mul _),integral_const_mul,integral_const_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left
      (h₀.2.2.trans (Real.exp_le_exp.mpr (hScale (le_max_left _ _)))) (sub_nonneg.mpr hq'))
      (mul_le_mul_of_nonneg_left
        (h₁.2.2.trans (Real.exp_le_exp.mpr (hScale (le_max_right _ _)))) hq)).trans_eq ?_
    ring
  obtain ⟨hI,hTop⟩ := hUpper t ht
  obtain ⟨hI',hTop'⟩ := hUpper (-t) (by simpa only [abs_neg] using ht)
  have hM : AEMeasurable (fun x : V ↦ t*F x) μ := by
    simpa only [Function.comp_def,Real.log_exp] using Real.measurable_log.comp_aemeasurable hI.aemeasurable
  have hFInt : Integrable (fun x : V ↦ t*F x) μ :=
    (hI.add hI').mono' hM.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        change ‖t*F x‖≤Real.exp (t*F x)+Real.exp (-t*F x)
        rw [Real.norm_eq_abs,abs_le]
        have h₁ := Real.add_one_le_exp (t*F x)
        have h₂ := Real.add_one_le_exp (-t*F x)
        have hp₁ := Real.exp_nonneg (t*F x)
        have hp₂ := Real.exp_nonneg (-t*F x)
        constructor <;> linarith only [h₁,h₂,hp₁,hp₂])
  have hJ := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all μ fun x ↦ mem_univ (t*F x)) hFInt hI
  have hNeg : Integrable (fun x ↦ -t*F x) μ := by
    convert hFInt.neg using 1
    ext x
    simp [neg_mul]
  have hJ' := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all μ fun x ↦ mem_univ (-t*F x)) hNeg hI'
  have hm : (∫ x, -t*F x ∂μ) = -(∫ x, t*F x ∂μ) := by simp only [neg_mul,integral_neg]
  rw [hm] at hJ'
  have hLower := Real.exp_le_exp.mp (hJ'.trans (by simpa only [abs_neg] using hTop'))
  exact ⟨hI,(Real.exp_le_exp.mpr (by linarith only [hLower])).trans hJ,hTop⟩

end NHBandPoisson
