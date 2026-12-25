module

public import NHBandPoisson.PoissonProbeTransverse
public import NHBandPoisson.PoissonProbeLogTail
public import NHBandPoisson.PinnedPencilDerivative

/-! Identify the derivative ratio of the two characteristic polynomials
on an open path with the Gaussian affine quotient. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal Matrix Classical

namespace NHBandPoisson

variable {W n : ℕ}

abbrev probeOpenSupport (W n : ℕ) : BoxEntrySupport W n := fun p ↦ OpenAdjacent p.1.1 p.2.1

abbrev probeOpenEmbedding (i : Site W n) : OpenRowColumns i ↪ Site W n :=
  Function.Embedding.subtype (fun j : Site W n ↦ OpenAdjacent i.1 j.1)

abbrev probeOpenExterior (i : Site W n) := BoxRowExterior (probeOpenSupport W n) i → ℂ

abbrev probeOpenBase (i : Site W n) (p : probeOpenExterior i) :=
  assembleBoxRowExterior (probeOpenSupport W n) i p

abbrev probeOpenMatrix (i : Site W n) (p : probeOpenExterior i) (x : OpenRowColumns i → ℂ) :=
  assembleSplitBoxRow (probeOpenSupport W n) i (p,x)

abbrev probeOpenValue (i : Site W n) (p : probeOpenExterior i) (u : ℂ) :=
  pinnedPencilCoefficients (probeOpenBase i p) i (probeOpenEmbedding i) u

abbrev probeOpenDerivative (i : Site W n) (p : probeOpenExterior i) (u : ℂ) :=
  pinnedPencilCoefficientDerivatives (probeOpenBase i p) i (probeOpenEmbedding i) u

private theorem probeOpen_charpoly (i : Site W n) (p : probeOpenExterior i)
    (x : OpenRowColumns i → ℂ) (u : ℂ)
    (hm : (principalMinor (shiftedBandMatrix (probeOpenBase i p) u) i).det ≠ 0) :
    (probeOpenMatrix i p x).charpoly.eval u =
      (gaussianRowAction (probeOpenValue i p u) x - u) *
        ((-1:ℂ) ^ Fintype.card (Site W n) *
          (principalMinor (shiftedBandMatrix (probeOpenBase i p) u) i).det) := by
  let A := probeOpenBase i p
  let X := probeOpenMatrix i p x
  have hX : principalMinor (shiftedBandMatrix X u) i =
      principalMinor (shiftedBandMatrix A u) i :=
    shiftedPrincipalMinor_addGaussianRow A u i (probeOpenEmbedding i) x
  have hm' : (principalMinor (shiftedBandMatrix X u) i).det ≠ 0 := by rw [hX]; exact hm
  have hA : pinnedRowResidual A u i = -u := by
    rw [pinnedRowResidual_eq_action_sub]
    simp [A,probeOpenBase,assembleBoxRowExterior,Matrix.mulVec,dotProduct]
  have hx : pinnedRowResidual X u i = gaussianRowAction (probeOpenValue i p u) x - u := by
    change pinnedRowResidual (addGaussianRow A i (probeOpenEmbedding i) x) u i = _
    rw [pinnedRowResidual_addGaussianRow,hA]
    rfl
  change X.charpoly.eval u = _
  rw [eval_charpoly_eq_det_neg_shifted,Matrix.det_neg,
    det_shiftedBandMatrix_eq_residual_mul_minor _ _ _ hm',hx,hX]
  change _ = _ * (_ * (principalMinor (shiftedBandMatrix A u) i).det)
  ring

set_option maxHeartbeats 500000 in
theorem poissonProbeSlope_open_eq (i : Site W n) (p : probeOpenExterior i)
    (x y : OpenRowColumns i → ℂ) (u : ℂ)
    (hm : (principalMinor (shiftedBandMatrix (probeOpenBase i p) u) i).det ≠ 0) :
    let a := probeOpenValue i p u
    let b := probeOpenDerivative i p u
    poissonProbeSlope i (probeOpenMatrix i p x) y u =
      ((gaussianRowAction b x - 1) * (gaussianRowAction a y - u) -
        (gaussianRowAction a x - u) * (gaussianRowAction b y - 1)) /
        (gaussianRowAction a y - u) ^ 2 / (W:ℂ) := by
  intro a b
  let A := probeOpenBase i p
  let X := probeOpenMatrix i p x
  let B := poissonProbeRow i y
  let f (v : OpenRowColumns i → ℂ) (w : ℂ) := gaussianRowAction (probeOpenValue i p w) v - w
  have he : X.updateRow i B = probeOpenMatrix i p y :=
    poissonProbeRow_update_spectral_slice i p x y
  by_cases hy : gaussianRowAction a y - u = 0
  · have hz : (X.updateRow i B).charpoly.eval u = 0 := by
      rw [he,probeOpen_charpoly i p y u hm,hy,zero_mul]
    change poissonProbeSlope i X y u = _
    unfold poissonProbeSlope
    simp only [show poissonProbeRow i y = B from rfl,hz,hy,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,div_zero,zero_div]
  have hn : (X.updateRow i B).charpoly.eval u ≠ 0 := by
    rw [he,probeOpen_charpoly i p y u hm]
    exact mul_ne_zero hy (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hm)
  have hd (v : OpenRowColumns i → ℂ) :
      HasDerivAt (f v) (gaussianRowAction b v - 1) u :=
    (hasDerivAt_pinnedPencilAction A i (probeOpenEmbedding i) v u hm).sub (hasDerivAt_id u)
  have heq : poissonRowRatio X i B =ᶠ[𝓝 u] fun w ↦ f x w / f y w := by
    filter_upwards [(analyticAt_shiftedPrincipalMinor_det A i u).continuousAt.eventually_ne hm]
      with w hw
    change X.charpoly.eval w / (X.updateRow i B).charpoly.eval w = _
    rw [he,probeOpen_charpoly i p x w hw,probeOpen_charpoly i p y w hw,
      mul_div_mul_right _ _ (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hw)]
  rw [poissonProbeSlope_eq i X y hn]
  exact congrArg (fun v : ℂ ↦ v / (W:ℂ)) (((hd x).div (hd y) hy).congr_of_eventuallyEq heq).deriv

end NHBandPoisson

