module

public import NHBandPoisson.OpenKernelNormalizedMoments
public import NHBandPoisson.AlignedAmplitudeParameters

/-! The two local forms of the normalized row moments. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

variable {W n : ℕ}

theorem three_width_mul_entryVariance (hW : 0 < W) :
    (3 * (W : ℂ)) * (entryVariance W : ℂ) = 1 := by
  exact_mod_cast (show (3 * (W : ℝ))*entryVariance W=1 by
    rw [entryVariance_eq_inv_three_width]
    exact mul_inv_cancel₀ (by positivity))

theorem kernelNormalizedRowSecondMoment_of_sources (a d : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (r c e j l : Site W (n+1)) (s t : ℝ)
    (hc : openPathColumnSource a μ r c = some (j,s))
    (he : openPathColumnSource a μ r e = some (l,t)) :
    kernelNormalizedRowSecondMoment a d z μ r c e =
      (s : ℂ)*(t : ℂ)*kernelCofactorRowSecondMoment z (alignedVector a μ)
        (Fin.last n,a) (Fin.last n,d) r j l := by
  simp [kernelNormalizedRowSecondMoment,hc,he]

theorem kernelNormalizedRowSecondMoment_transverse (hW : 0 < W) (a d : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (r c e : Site W (n+1)) (hr : r ≠ (Fin.last n,d))
    (hc : c.2≠a) (he : e.2≠a) (hS : 0 < openKernelNeighborMass (alignedVector a μ) r.1) :
    kernelNormalizedRowSecondMoment a d z μ r c e =
      (if c=e ∧ OpenAdjacent r.1 c.1 then 1 else 0) +
        (if c=e ∧ r=c then (3*(W : ℂ))*((‖z‖^2 : ℝ) : ℂ) else 0) := by
  have hsq : (Real.sqrt (3*W) : ℂ)*(Real.sqrt (3*W) : ℂ) = 3*(W : ℂ) := by
    rw [← Complex.ofReal_mul,← pow_two,Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  rw [kernelNormalizedRowSecondMoment_of_sources a d z μ r c e c e _ _
    (openPathColumnSource_transverse a μ r c hc) (openPathColumnSource_transverse a μ r e he),hsq,
    kernelCofactorRowSecondMoment_aligned_transverse a z μ _ _ r c e hr hc he hS,
    mul_add]
  split_ifs <;> simp [three_width_mul_entryVariance hW]

theorem kernelNormalizedRowSecondMoment_cross (a d : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (r c e : Site W (n+1)) (hr : r ≠ (Fin.last n,d))
    (hc : ∀ j s, openPathColumnSource a μ r c = some (j,s) → j.2=a)
    (he : e.2≠a) (hS : 0 < openKernelNeighborMass (alignedVector a μ) r.1) :
    kernelNormalizedRowSecondMoment a d z μ r c e = 0 := by
  cases hx : openPathColumnSource a μ r c with
  | none => simp [kernelNormalizedRowSecondMoment,hx]
  | some p =>
    rcases p with ⟨j,s⟩
    rw [kernelNormalizedRowSecondMoment_of_sources a d z μ r c e j e _ _ hx
      (openPathColumnSource_transverse a μ r e he),
      kernelCofactorRowSecondMoment_aligned_cross_zero a z μ _ _ r j e hr (hc _ _ hx) he hS,
      mul_zero]

theorem kernelNormalizedRowSecondMoment_eq_zero_of_noSource (a d : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (r c e : Site W (n+1))
    (h : openPathColumnSource a μ r c = none ∨ openPathColumnSource a μ r e = none) :
    kernelNormalizedRowSecondMoment a d z μ r c e = 0 := by
  rcases h with h | h <;> simp [kernelNormalizedRowSecondMoment,h]

/-- The centered part on mass-weighted outward columns is exactly the
local covariance. Only retained distinguished rows contribute a mean. -/
theorem kernelNormalizedRowSecondMoment_outward (hW : 0 < W) (a d : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (hμ : ∀ b, 0 ≤ μ b) (r c e : Site W (n+1))
    (hr : r ≠ (Fin.last n,d)) (j l : Fin (n+1)) (s t : ℝ)
    (hc : openPathColumnSource a μ r c = some ((j,a),s*Real.sqrt (3*W)*Real.sqrt (μ j)))
    (he : openPathColumnSource a μ r e = some ((l,a),t*Real.sqrt (3*W)*Real.sqrt (μ l)))
    (hj : OpenAdjacent r.1 j) (hl : OpenAdjacent r.1 l) (hjn : j≠r.1) (hln : l≠r.1)
    (hS : 0 < openKernelNeighborMass (alignedVector a μ) r.1) :
    let S := (openKernelNeighborMass (alignedVector a μ) r.1 : ℂ)
    kernelNormalizedRowSecondMoment a d z μ r c e =
      (s : ℂ)*(t : ℂ) * (((if j=l then (μ j : ℂ) else 0) - (μ j : ℂ)*(μ l : ℂ)/S) +
        if r.2=a then (3*(W : ℂ))*((‖z‖^2 : ℝ) : ℂ)*(μ r.1 : ℂ)*(μ j : ℂ)*(μ l : ℂ)/S^2 else 0) := by
  let v := alignedVector a μ
  let M := kernelCofactorRowSecondMoment z v (Fin.last n,a) (Fin.last n,d) r
  let w := (3 : ℂ)*(W : ℂ)
  let u := (Real.sqrt (3*W) : ℂ)
  let S := (openKernelNeighborMass v r.1 : ℂ)
  have hu : u*u=w := by
    unfold u w
    rw [← Complex.ofReal_mul,← pow_two,Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  have hmul : (s : ℂ)*u*(Real.sqrt (μ j) : ℂ)*((t : ℂ)*u*(Real.sqrt (μ l) : ℂ))*M (j,a) (l,a) =
      (s : ℂ)*(t : ℂ)*w*((Real.sqrt (μ j) : ℂ)*(Real.sqrt (μ l) : ℂ)*M (j,a) (l,a)) := by
    rw [← hu]
    ring
  dsimp only
  rw [kernelNormalizedRowSecondMoment_of_sources a d z μ r c e _ _ _ _ hc he]
  push_cast only [Complex.ofReal_mul]
  change (s : ℂ)*u*(Real.sqrt (μ j) : ℂ)*((t : ℂ)*u*(Real.sqrt (μ l) : ℂ))*M (j,a) (l,a) = _
  rw [hmul, kernelCofactorRowSecondMoment_weighted_outward a z μ hμ _ _ r hr j l hj hl hjn hln hS]
  set V := (if j=l then (μ j : ℂ) else 0) - (μ j : ℂ)*(μ l : ℂ)/S
  have hv : w*(entryVariance W : ℂ)=1 := three_width_mul_entryVariance hW
  change (s : ℂ)*(t : ℂ)*w*((entryVariance W : ℂ)*V + _) = _
  rw [mul_assoc ((s : ℂ)*(t : ℂ)),mul_add,← mul_assoc w, hv,one_mul]
  congr 1
  split_ifs
  · dsimp only [w]; ring
  · simp

end NHBandPoisson
