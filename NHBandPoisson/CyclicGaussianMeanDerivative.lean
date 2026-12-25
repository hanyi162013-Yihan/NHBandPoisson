module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Rotation invariance makes the average derivative of a cyclic
Gaussian energy constant across coordinate directions. If the energy
is invariant in the constant direction, this average derivative vanishes. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff

namespace NHBandPoisson

def cyclicGaussianRotate (ℓ : ℕ) :
    EuclideanSpace ℝ (Fin ℓ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin ℓ) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate ℓ)

theorem cyclicGaussianRotate_apply {ℓ : ℕ} (x : EuclideanSpace ℝ (Fin ℓ)) (i : Fin ℓ) :
    cyclicGaussianRotate ℓ x i = x ((finRotate ℓ).symm i) := rfl

theorem integral_fderiv_stdGaussian_eq_zero_of_cyclic_and_constant
    {k : ℕ} {f : EuclideanSpace ℝ (Fin (k + 1)) → ℝ}
    (hf : ContDiff ℝ 1 f) {B : ℝ} (hB : ∀ x, ‖fderiv ℝ f x‖ ≤ B)
    (hRotate : ∀ x, f (cyclicGaussianRotate (k + 1) x) = f x)
    (hConst : ∀ x (t : ℝ), f (x + t • WithLp.toLp 2 (fun _ : Fin (k + 1) ↦ (1 : ℝ))) = f x)
    (v : EuclideanSpace ℝ (Fin (k + 1))) :
    (∫ x, fderiv ℝ f x v ∂stdGaussian (EuclideanSpace ℝ (Fin (k + 1)))) = 0 := by
  let E := EuclideanSpace ℝ (Fin (k + 1))
  let μ := stdGaussian E
  let R := cyclicGaussianRotate (k + 1)
  let L := R.toContinuousLinearEquiv.toContinuousLinearMap
  let D := fderiv ℝ f
  let A := ∫ x, D x ∂μ
  let w : E := WithLp.toLp 2 (fun _ ↦ 1)
  have hD : Continuous D := hf.continuous_fderiv (by norm_num)
  have hDI : Integrable D μ :=
    ⟨hD.measurable.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := B) (ae_of_all _ hB)⟩
  have hA (u : E) : (∫ x, D x u ∂μ) = A u :=
    (ContinuousLinearMap.apply ℝ ℝ u).integral_comp_comm hDI
  have hf' := hf.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have hDF (x u : E) : D (R x) (R u) = D x u := by
    have h := (hf' (L x)).hasFDerivAt.comp x L.hasFDerivAt
    rw [show f ∘ L = f from funext hRotate] at h
    exact (congrArg (fun g : E →L[ℝ] ℝ ↦ g u) h.fderiv).symm
  have hRA (u : E) : A (R u) = A u := by
    have hPush := integral_map (μ := μ) R.continuous.measurable.aemeasurable
      ((hD.clm_apply (continuous_const (y := R u))).measurable.aestronglyMeasurable)
    rw [show μ.map R = μ from stdGaussian_map R] at hPush
    rw [← hA, ← hA, hPush]
    exact integral_congr_ae (ae_of_all _ fun x ↦ hDF x u)
  have hDW (x : E) : D x w = 0 := by
    let line (t : ℝ) := x + t • w
    have hLine : HasDerivAt line w 0 := by
      simpa only [line, one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add x
    have h := (hf' (line 0)).hasFDerivAt.comp_hasDerivAt 0 hLine
    have h₀ : line 0 = x := by simp [line]
    rw [h₀, show f ∘ line = fun _ ↦ f x from funext (hConst x)] at h
    exact h.unique (hasDerivAt_const 0 (f x))
  have hAW : A w = 0 := by
    rw [← hA]
    simp_rw [hDW, integral_zero]
  let b := EuclideanSpace.basisFun (Fin (k + 1)) ℝ
  have hRB (j : Fin k) : R (b j.castSucc) = b j.succ := by
    have he : finRotate (k + 1) j.castSucc = j.succ := finRotate_of_lt j.isLt
    simp only [R, cyclicGaussianRotate, b, EuclideanSpace.basisFun_apply, EuclideanSpace.single,
      LinearIsometryEquiv.piLpCongrLeft_single, he]
  have hSame (i : Fin (k + 1)) : A (b i) = A (b 0) := by
    refine Fin.induction rfl (fun j hj ↦ ?_) i
    rw [← hRB j, hRA, hj]
  have hw : (∑ i, b i) = w := by
    have h := b.sum_repr w
    simpa only [b, EuclideanSpace.basisFun_repr, w, PiLp.toLp_apply, one_smul] using h
  have hB₀ : A (b 0) = 0 := by
    rw [← hw, map_sum] at hAW
    simp only [hSame, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hAW
    exact (mul_eq_zero.mp hAW).resolve_left (by positivity)
  have hv : A v = 0 := by
    rw [← b.sum_repr v, map_sum]
    simp only [map_smul, hSame, hB₀, smul_zero, Finset.sum_const_zero]
  exact (hA v).trans hv

end NHBandPoisson
