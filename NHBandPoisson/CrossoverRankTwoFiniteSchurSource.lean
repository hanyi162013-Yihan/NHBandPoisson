module

public import NHBandPoisson.CrossoverRankTwoSchurSource
public import NHBandPoisson.CrossoverSourcePositiveFiniteCost

/-! Exact finite two-point source on the ring.  The site Gram and its
three-site average give different shifts for the two diagonal marks. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ComplexOrder ComplexConjugate NNReal

namespace NHBandPoisson

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

def crossoverRankTwoSiteSchurCost (F S : M) (z w u : ℂ) : ℝ :=
  (F 0 0).re / (S 0 0).re * Complex.normSq z +
    (F.det.re * (S 0 0).re) / ((F 0 0).re * S.det.re) * Complex.normSq w +
    ((F 0 0).re * (S 0 0).re / S.det.re) *
      Complex.normSq (u + (F 0 1 / F 0 0)*w - (S 0 1 / S 0 0)*z)

theorem crossoverSourcePositiveMassTrace_rankTwo_mixed (F S : M)
    (hF : F.PosDef) (hS : S.PosDef) (z w u : ℂ) :
    crossoverSourcePositiveMassTrace !![z,u;0,w] (F,S) =
      (crossoverRankTwoSiteSchurCost F S z w u : ℂ) := by
  have real_eq {a : ℂ} (ha : 0 < a) : (a.re : ℂ) = a := by
    apply Complex.ext <;> simp [(Complex.pos_iff.mp ha).2]
  have hF₀ : conj (F 0 0) = F 0 0 := hF.isHermitian.apply 0 0
  have hF₁ : conj (F 0 1) = F 1 0 := hF.isHermitian.apply 1 0
  have hS₀ : conj (S 0 0) = S 0 0 := hS.isHermitian.apply 0 0
  have hS₁ : conj (S 0 1) = S 1 0 := hS.isHermitian.apply 1 0
  unfold crossoverRankTwoSiteSchurCost crossoverSourcePositiveMassTrace
  simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_mul, real_eq hF.diag_pos,
    real_eq hS.diag_pos, real_eq hF.det_pos, real_eq hS.det_pos, Complex.normSq_eq_conj_mul_self,
    map_add, map_sub, map_div₀, map_mul, hF₀, hF₁, hS₀, hS₁]
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two]
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    smul_eq_mul, div_eq_mul_inv]
  field_simp [hS.det_pos.ne', (hF.diag_pos (i := 0)).ne', (hS.diag_pos (i := 0)).ne']
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  ring

theorem ginibreSchurMassCost_rankTwo {l : ℕ} (F : Fin (l+1) → M)
    (hF : ∀ i, (F i).PosDef) (z w u : ℂ) :
    ginibreSchurMassCost F !![z,u;0,w] =
      ∑ i, crossoverRankTwoSiteSchurCost (F i)
        (frameMassThreePointAverage (finRotate (l+1)) F i) z w u := by
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg Complex.re (crossoverSourcePositiveMassTrace_rankTwo_mixed _ _
    (hF i) (frameMassThreePointAverage_posDef _ F hF i) z w u)

private theorem sum_squares_centered {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (g : ι → ℂ) (d : ℂ) (hd : ∑ i, (p i : ℂ)*(g i-d) = 0) (u : ℂ) :
    (∑ i, p i * Complex.normSq (u+g i)) =
      (∑ i, p i * Complex.normSq (-d+g i)) + (∑ i, p i) * Complex.normSq (u+d) := by
  let r i := g i-d
  have hRe : ∑ i, p i * (r i).re = 0 := by
    simpa only [Complex.re_sum, Complex.re_ofReal_mul, Complex.zero_re] using congrArg Complex.re hd
  have hIm : ∑ i, p i * (r i).im = 0 := by
    simpa only [Complex.im_sum, Complex.im_ofReal_mul, Complex.zero_im] using congrArg Complex.im hd
  have hi (i) : p i * Complex.normSq (u+g i) = p i * Complex.normSq (-d+g i) +
      p i * Complex.normSq (u+d) + (2*(u+d).re)*(p i*(r i).re) +
      (2*(u+d).im)*(p i*(r i).im) := by
    simp only [r, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.neg_re, Complex.neg_im]
    ring
  simp_rw [hi, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hRe, hIm,
    mul_zero, add_zero]

/-- At finite length all upper-pin dependence of the positive Schur cost
is one circular Gaussian. Its precision and its two regression coefficients
are independent of the marks. The residual is the original cost at the
minimizing pin. -/
theorem exists_ginibreSchurMassCost_rankTwo_gaussian {l : ℕ} (F : Fin (l+1) → M)
    (hF : ∀ i, (F i).PosDef) :
    ∃ (A : ℝ) (a b : ℂ), 0 < A ∧ ∀ z w : ℂ,
      let d := a*w-b*z
      let E := fun u : ℂ ↦ ginibreSchurMassCost F !![z,u;0,w]
      (∀ u, E u = E (-d) + A * Complex.normSq (u+d)) ∧
      ∀ f : ℂ → ℂ, (∫ u, Real.exp (-E u) • f u) =
        ((Real.pi / A) * Real.exp (-E (-d))) •
          ∫ v, f (v-d) ∂circularGaussian (Real.toNNReal ((2*A)⁻¹)) := by
  let S := frameMassThreePointAverage (finRotate (l+1)) F
  have hS (i) : (S i).PosDef := frameMassThreePointAverage_posDef _ F hF i
  let p (i) := (F i 0 0).re * (S i 0 0).re / (S i).det.re
  let c (i) := F i 0 1 / F i 0 0
  let e (i) := S i 0 1 / S i 0 0
  let A := ∑ i, p i
  have hA : 0 < A := Finset.sum_pos (fun i _ ↦ div_pos
    (mul_pos (Complex.pos_iff.mp ((hF i).diag_pos (i := 0))).1
      (Complex.pos_iff.mp ((hS i).diag_pos (i := 0))).1)
    (Complex.pos_iff.mp (hS i).det_pos).1) Finset.univ_nonempty
  have hAc : (A:ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  let a := (∑ i, (p i : ℂ)*c i) / A
  let b := (∑ i, (p i : ℂ)*e i) / A
  refine ⟨A,a,b,hA,?_⟩
  intro z w d E
  let g i := c i*w - e i*z
  have hCenter : ∑ i, (p i : ℂ)*(g i-d) = 0 := by
    simp only [g, d, mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have mass : (∑ i, (p i : ℂ)) = (A : ℂ) := by simp [A]
    rw [mass]
    dsimp only [a,b]
    field_simp
    ring
  have hSplit (u : ℂ) : E u = E (-d) + A * Complex.normSq (u+d) := by
    dsimp only [E]
    rw [ginibreSchurMassCost_rankTwo F hF, ginibreSchurMassCost_rankTwo F hF]
    simp only [crossoverRankTwoSiteSchurCost, Finset.sum_add_distrib]
    have hVar := sum_squares_centered p g d hCenter u
    simp only [g, ← add_sub_assoc] at hVar
    linarith only [hVar]
  refine ⟨hSplit, fun f ↦ ?_⟩
  have hG := integral_schurPin_gaussian_of_square hA (E (-d)) d E hSplit f
  have hσ : Real.toNNReal ((2*A)⁻¹) = ⟨(2*A)⁻¹, by positivity⟩ := by
    ext
    exact Real.coe_toNNReal _ (by positivity)
  rwa [hσ]

/-- Elimination for the actual microscopic positive cost at every positive
finite width. The scalar precision includes the physical normalization
by the number of sites. -/
theorem exists_crossoverSourcePositiveFiniteCost_rankTwo_gaussian {l : ℕ}
    {W : ℝ} (hW : 0 < W) (x : GinibreHermitianComponent 2 → RingIncrements (l+1)) :
    ∃ (A : ℝ) (a b : ℂ), 0 < A ∧ ∀ z w : ℂ,
      let d := a*w-b*z
      let E := fun u : ℂ ↦ crossoverSourcePositiveFiniteCost W !![z,u;0,w] x
      (∀ u, E u = E (-d) + A * Complex.normSq (u+d)) ∧
      ∀ f : ℂ → ℂ, (∫ u, Real.exp (-E u) • f u) =
        ((Real.pi / A) * Real.exp (-E (-d))) •
          ∫ v, f (v-d) ∂circularGaussian (Real.toNNReal ((2*A)⁻¹)) := by
  let F := ginibreFrameSiteMass (ginibreFramePhysicalPrefix x)
  have hF (i) : (F i).PosDef := Matrix.PosDef.mul_conjTranspose_self _
    (Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
      (ginibreFramePhysicalPrefix_isUnit_det x i)))
  obtain ⟨P,a,b,hP,hPin⟩ := exists_ginibreSchurMassCost_rankTwo_gaussian F hF
  let L : ℝ := l+1
  have hL : 0 < L := by dsimp [L]; positivity
  have hScale (T : M) : crossoverSourcePositiveFiniteCost W T x = ginibreSchurMassCost F T / L := by
    rw [crossoverSourcePositiveFiniteCost_eq_gridAverage hW]
    have hC : (l+1:ℂ) = (L:ℂ) := by dsimp [L]; push_cast; rfl
    rw [hC, Complex.div_ofReal_re, Complex.re_sum]
    rfl
  have hA := div_pos hP hL
  refine ⟨P/L,a,b,hA,?_⟩
  intro z w d E
  have hSplit (u : ℂ) : E u = E (-d) + (P/L) * Complex.normSq (u+d) := by
    dsimp only [E]
    have he : ginibreSchurMassCost F !![z,u;0,w] =
        ginibreSchurMassCost F !![z,-d;0,w] + P * Complex.normSq (u+d) := (hPin z w).1 u
    rw [hScale, hScale, he]
    ring
  refine ⟨hSplit, fun f ↦ ?_⟩
  have hσ : Real.toNNReal ((2*(P/L))⁻¹) = ⟨(2*(P/L))⁻¹, by positivity⟩ := by
    ext
    exact Real.coe_toNNReal _ (by positivity)
  rw [hσ]
  exact integral_schurPin_gaussian_of_square hA _ _ _ hSplit f

end NHBandPoisson
