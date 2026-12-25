module

public import NHBandPoisson.OpenKernelOutwardBonds
public import NHBandPoisson.OpenKernelMomentSectors
public import NHBandPoisson.BondCovariance

/-! The outward covariance plus a distributed distinguished mean gives
exactly the signed local bond matrix of Appendix D. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

variable {W n : ℕ}

theorem kernelNormalizedRowMean_outward (a d : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (hμ : ∀ b, 0 ≤ μ b) (r c : Site W (n+1)) (hr : r ≠ (Fin.last n,d))
    (j : Fin (n+1)) (s : ℝ) (h : openPathColumnSource a μ r c =
      some ((j,a),s*Real.sqrt (3*W)*Real.sqrt (μ j)))
    (hj : OpenAdjacent r.1 j) (hn : j ≠ r.1) :
    kernelNormalizedRowMean a d z μ r c = if r.2=a then
      (s : ℂ)*(Real.sqrt (3*W) : ℂ)*z*(Real.sqrt (μ r.1) : ℂ)*(μ j : ℂ)/
        (openKernelNeighborMass (alignedVector a μ) r.1 : ℂ) else 0 := by
  unfold kernelNormalizedRowMean openPathSelectColumn
  rw [h]
  change ((s*Real.sqrt (3*W)*Real.sqrt (μ j) : ℝ) : ℂ) *
    kernelCofactorRowMean z (alignedVector a μ) (Fin.last n,a) (Fin.last n,d) r (j,a) = _
  rw [kernelCofactorRowMean_aligned_outward a z μ _ _ r hr j hj hn]
  have hj' : (Real.sqrt (μ j) : ℂ)^2 = (μ j : ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (hμ j)]
  split_ifs
  · push_cast only [Complex.ofReal_mul]
    rw [← hj']
    ring
  · simp

theorem kernelNormalizedRowMean_outer_outward (a d : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (hμ : ∀ b, 0 ≤ μ b) (r c e : Site W (n+1)) (hr : r ≠ (Fin.last n,d))
    (j l : Fin (n+1)) (s t : ℝ)
    (hc : openPathColumnSource a μ r c = some ((j,a),s*Real.sqrt (3*W)*Real.sqrt (μ j)))
    (he : openPathColumnSource a μ r e = some ((l,a),t*Real.sqrt (3*W)*Real.sqrt (μ l)))
    (hj : OpenAdjacent r.1 j) (hl : OpenAdjacent r.1 l) (hjn : j≠r.1) (hln : l≠r.1) :
    let S := (openKernelNeighborMass (alignedVector a μ) r.1 : ℂ)
    kernelNormalizedRowMean a d z μ r c * conj (kernelNormalizedRowMean a d z μ r e) =
      (s : ℂ)*(t : ℂ)*(if r.2=a then
        (3*(W : ℂ))*((‖z‖^2 : ℝ) : ℂ)*(μ r.1 : ℂ)*(μ j : ℂ)*(μ l : ℂ)/S^2 else 0) := by
  let S := (openKernelNeighborMass (alignedVector a μ) r.1 : ℂ)
  let u := (Real.sqrt (3*W) : ℂ)
  let m := (Real.sqrt (μ r.1) : ℂ)
  have hu : u^2=3*(W : ℂ) := by
    unfold u
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  have hm : m^2=(μ r.1 : ℂ) := by
    unfold m
    rw [← Complex.ofReal_pow, Real.sq_sqrt (hμ r.1)]
  have hz : z*conj z=((‖z‖^2 : ℝ) : ℂ) := by rw [Complex.ofReal_pow,Complex.mul_conj']
  dsimp only
  rw [kernelNormalizedRowMean_outward a d z μ hμ r c hr j s hc hj hjn,
    kernelNormalizedRowMean_outward a d z μ hμ r e hr l t he hl hln]
  by_cases ha : r.2=a
  · simp only [ite_eq_left ha,map_div₀,map_mul,Complex.conj_ofReal]
    change (s : ℂ)*u*z*m*(μ j : ℂ)/S*((t : ℂ)*u*conj z*m*(μ l : ℂ)/S) = _
    calc
      _ = (s : ℂ)*(t : ℂ)*u^2*(z*conj z)*m^2*(μ j : ℂ)*(μ l : ℂ)/S^2 := by
        rw [div_mul_div_comm]
        ring
      _ = _ := by rw [hu,hz,hm]; ring
  · simp [ha]

theorem kernelNormalizedCenteredMoment_outward (hW : 0 < W) (a d : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (hμ : ∀ b, 0 ≤ μ b) (r c e : Site W (n+1))
    (hr : r ≠ (Fin.last n,d)) (j l : Fin (n+1)) (s t : ℝ)
    (hc : openPathColumnSource a μ r c = some ((j,a),s*Real.sqrt (3*W)*Real.sqrt (μ j)))
    (he : openPathColumnSource a μ r e = some ((l,a),t*Real.sqrt (3*W)*Real.sqrt (μ l)))
    (hj : OpenAdjacent r.1 j) (hl : OpenAdjacent r.1 l) (hjn : j≠r.1) (hln : l≠r.1)
    (hS : 0 < openKernelNeighborMass (alignedVector a μ) r.1) :
    kernelNormalizedCenteredMoment a d μ r c e = (s : ℂ)*(t : ℂ)*
      ((if j=l then (μ j : ℂ) else 0) - (μ j : ℂ)*(μ l : ℂ)/(openKernelNeighborMass (alignedVector a μ) r.1 : ℂ)) := by
  have hn := congrArg (fun M : BandMatrix W (n+1) ↦ M c e)
    (kernelNormalizedRowSecondMoment_eq_centered_add_mean a d z μ r)
  simp only [Matrix.add_apply,Matrix.vecMulVec_apply,Pi.star_apply,Complex.star_def] at hn
  rw [kernelNormalizedRowSecondMoment_outward hW a d z μ hμ r c e hr j l s t hc he hj hl hjn hln hS,
    kernelNormalizedRowMean_outer_outward a d z μ hμ r c e hr j l s t hc he hj hl hjn hln] at hn
  linear_combination -hn

end NHBandPoisson
