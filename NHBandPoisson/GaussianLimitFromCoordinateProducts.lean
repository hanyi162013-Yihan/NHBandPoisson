module

public import NHBandPoisson.GaussianCoordinateCharacteristic

/-! Gaussian resampling of each coordinate determines the full
limiting characteristic function by induction on its support. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Topology Matrix

namespace NHBandPoisson

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "E" => EuclideanSpace ℝ ι

def finiteGaussianQuadratic (S : Matrix ι ι ℝ) (s : Finset ι) (t : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, t i*S i j*t j

omit [Fintype ι] in
theorem finiteGaussianQuadratic_insert {S : Matrix ι ι ℝ}
    (hSym : ∀ i j, S i j = S j i) (t : ι → ℝ) {s : Finset ι} {i : ι} (hi : i ∉ s) :
    finiteGaussianQuadratic S (insert i s) t =
      finiteGaussianQuadratic S s t+t i^2*S i i+2*t i*(∑ j ∈ s, t j*S i j) := by
  have hRow : (∑ j ∈ s, t i*S i j*t j) = t i*(∑ j ∈ s, t j*S i j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  have hCol : (∑ j ∈ s, t j*S j i*t i) = t i*(∑ j ∈ s, t j*S i j) := by
    rw [← hRow]
    exact Finset.sum_congr rfl (fun j _ ↦ by rw [hSym j i]; ring)
  simp only [finiteGaussianQuadratic,Finset.sum_insert hi,Finset.sum_add_distrib,hRow,hCol]
  ring

theorem charFun_multivariateGaussian_eq_finiteGaussianQuadratic
    (S : Matrix ι ι ℝ) (hS : S.PosSemidef) (t : E) :
    charFun (multivariateGaussian 0 S) t =
      Complex.exp (-(finiteGaussianQuadratic S Finset.univ (fun i ↦ t i) : ℂ)/2) := by
  rw [charFun_multivariateGaussian hS]
  have hQ : WithLp.ofLp t ⬝ᵥ (S *ᵥ WithLp.ofLp t) =
      finiteGaussianQuadratic S Finset.univ (fun i ↦ t i) := by
    simp only [Matrix.mulVec,dotProduct,finiteGaussianQuadratic,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ by
      change t i*(S i j*t j) = t i*S i j*t j
      ring))
  simp [hQ,neg_div]

set_option maxHeartbeats 7000000 in
theorem tendsto_multivariateGaussian_of_coordinateResamples
    (P : ℕ → ProbabilityMeasure E) (v : ℝ≥0) (hv : 0 < v)
    (S : Matrix ι ι ℝ) (hS : S.PosSemidef) (hDiag : ∀ i, S i i = (v:ℝ))
    (a : ι → ℕ → ι → ℝ) (R : ι → ℕ → ProbabilityMeasure E)
    (hA : ∀ i j, Tendsto (fun n ↦ a i n j) atTop (𝓝 (S i j/(v:ℝ))))
    (hOne : ∀ i n, a i n i = 1)
    (hZero : ∀ i n, ∀ᵐ x ∂(R i n : Measure E), x i = 0)
    (hTV : ∀ i, Tendsto (fun n ↦ tvDist (P n : Measure E)
      (gaussianCoordinateResample v (a i n) (R i n) : Measure E)) atTop (𝓝 0)) :
    Tendsto P atTop (𝓝 (⟨multivariateGaussian 0 S,inferInstance⟩ : ProbabilityMeasure E)) := by
  have hSym (i j : ι) : S i j = S j i := by
    have h := congrFun (congrFun hS.isHermitian.eq j) i
    exact h
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  let C (n : ℕ) (s : Finset ι) := finiteCoordinateCharacteristic (P n : Measure E) s (fun i ↦ t i)
  let Q (s : Finset ι) := finiteGaussianQuadratic S s (fun i ↦ t i)
  have hLim (s : Finset ι) : Tendsto (fun n ↦ C n s) atTop (𝓝 (Complex.exp (-(Q s:ℂ)/2))) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [C,Q,finiteGaussianQuadratic,finiteCoordinateCharacteristic,finiteCoordinateSum,
        Finset.sum_empty,Complex.ofReal_zero,neg_zero,zero_div,zero_mul,Complex.exp_zero]
      simp
    | @insert i s hi ih =>
      let Y (n : ℕ) := gaussianCoordinateResample v (a i n) (R i n)
      let D (n : ℕ) (u : Finset ι) := finiteCoordinateCharacteristic (Y n : Measure E) u (fun j ↦ t j)
      let A (n : ℕ) := ∑ j ∈ s, t j*a i n j
      let B := ∑ j ∈ s, t j*(S i j/(v:ℝ))
      let G := charFun (gaussianReal 0 v)
      have hD (u : Finset ι) : Tendsto (fun n ↦ C n u-D n u) atTop (𝓝 0) := by
        apply tendsto_iff_norm_sub_tendsto_zero.mpr
        simp only [sub_zero]
        have h := (hTV i).const_mul (2:ℝ)
        rw [mul_zero] at h
        exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦
          norm_finiteCoordinateCharacteristic_sub_le (P n : Measure E) (Y n : Measure E) u _) h
      have hOld : Tendsto (fun n ↦ D n s) atTop (𝓝 (Complex.exp (-(Q s:ℂ)/2))) := by
        have h := ih.sub (hD s)
        rw [sub_zero] at h
        exact h.congr fun n ↦ sub_sub_cancel _ _
      have hFactor (n : ℕ) : D n (insert i s) = (G (t i+A n)/G (A n))*D n s := by
        simp only [D,Y,finiteCoordinateCharacteristic_gaussianCoordinateResample,
          Finset.sum_insert hi,hOne,mul_one,finiteCoordinateCharacteristic_insert_of_ae_zero
            (R i n) s _ hi (hZero i n)]
        have hG : G (A n) ≠ 0 := by
          unfold G
          rw [charFun_gaussianReal]
          exact Complex.exp_ne_zero _
        change G (t i+A n)*_ = (G (t i+A n)/G (A n))*(G (A n)*_)
        rw [← mul_assoc,div_mul_cancel₀ _ hG]
      have hA₁ : Tendsto A atTop (𝓝 B) :=
        tendsto_finsetSum _ (fun j _ ↦ (hA i j).const_mul _)
      have hF : Continuous (fun b : ℝ ↦ Complex.exp
          (-((v:ℝ):ℂ)*(((t i+b:ℝ):ℂ)^2-(b:ℂ)^2)/2)) := by fun_prop
      have hRatio :
          Tendsto (fun n ↦ G (t i+A n)/G (A n)) atTop
            (𝓝 (Complex.exp (-((v:ℝ):ℂ)*(((t i+B:ℝ):ℂ)^2-(B:ℂ)^2)/2))) := by
        refine ((hF.tendsto B).comp hA₁).congr fun n ↦ ?_
        change Complex.exp (-((v:ℝ):ℂ)*(((t i+A n:ℝ):ℂ)^2-(A n:ℂ)^2)/2) =
          G (t i+A n)/G (A n)
        simp only [G,charFun_gaussianReal,Complex.ofReal_zero,zero_mul,mul_zero,zero_sub,
          ← Complex.exp_sub]
        apply congrArg Complex.exp
        push_cast
        ring
      have hSum : (v:ℝ)*B = ∑ j ∈ s, t j*S i j := by
        rw [show (v:ℝ)*B = ∑ j ∈ s, (v:ℝ)*(t j*(S i j/(v:ℝ))) from Finset.mul_sum _ _ _]
        exact Finset.sum_congr rfl (fun j _ ↦ by
          have hVr : (v:ℝ) ≠ 0 := by exact_mod_cast hv.ne'
          field_simp [hVr])
      have hQ : Q (insert i s) = Q s+(v:ℝ)*((t i+B)^2-B^2) := by
        simp only [Q,finiteGaussianQuadratic_insert hSym _ hi,hDiag]
        calc
          _ = Q s+t i^2*(v:ℝ)+2*t i*((v:ℝ)*B) := by rw [hSum]
          _ = _ := by ring
      have hAdd : Complex.exp (-((v:ℝ):ℂ)*(((t i+B:ℝ):ℂ)^2-(B:ℂ)^2)/2) *
          Complex.exp (-(Q s:ℂ)/2) = Complex.exp (-(Q (insert i s):ℂ)/2) := by
        rw [← Complex.exp_add,hQ]
        congr 1
        push_cast
        ring
      have hNew := hRatio.mul hOld
      rw [hAdd] at hNew
      have hNew' := hNew.congr fun n ↦ (hFactor n).symm
      have hFull := hNew'.add (hD (insert i s))
      rw [add_zero] at hFull
      exact hFull.congr fun n ↦ by abel
  simpa only [C,Q,finiteCoordinateCharacteristic_univ,ProbabilityMeasure.coe_mk,
    charFun_multivariateGaussian_eq_finiteGaussianQuadratic S hS] using hLim Finset.univ

end NHBandPoisson
