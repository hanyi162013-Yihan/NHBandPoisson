module

public import NHBandPoisson.OpenKernelNormalizedMeans

/-! All retained centered rows in a block have the same covariance. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

variable {W n : ℕ}

theorem openPathColumnSource_eq_of_block_eq (a : Fin W) (μ : Fin (n+1) → ℝ)
    (r s c : Site W (n+1)) (h : r.1=s.1) :
    openPathColumnSource a μ r c = openPathColumnSource a μ s c := by
  unfold openPathColumnSource
  rw [h]

theorem kernelNormalizedCenteredMoment_formula (a d : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (r c e : Site W (n+1)) (hr : r ≠ (Fin.last n,d))
    (hS : 0 < openKernelNeighborMass (alignedVector a μ) r.1) :
    let v := alignedVector a μ
    kernelNormalizedCenteredMoment a d μ r c e =
      match openPathColumnSource a μ r c, openPathColumnSource a μ r e with
      | some (j,s), some (l,t) =>
        (s : ℂ)*(t : ℂ)*(entryVariance W : ℂ)*
          (if OpenAdjacent r.1 j.1 ∧ OpenAdjacent r.1 l.1 then
            (if j=l then 1 else 0)-conj (v j)*v l/(openKernelNeighborMass v r.1 : ℂ) else 0)
      | _, _ => 0 := by
  let v := alignedVector a μ
  let U := kernelCofactorRowMean z v (Fin.last n,a) (Fin.last n,d) r
  let M := kernelNormalizedCenteredMoment a d μ r
  have h := congrArg (fun B : BandMatrix W (n+1) ↦ B c e)
    (kernelNormalizedRowSecondMoment_eq_centered_add_mean a d z μ r)
  simp only [Matrix.add_apply,Matrix.vecMulVec_apply,Pi.star_apply,Complex.star_def,
    kernelNormalizedRowMean,openPathSelectColumn] at h
  dsimp only
  change kernelNormalizedRowSecondMoment a d z μ r c e = M c e +
    (match openPathColumnSource a μ r c with
      | none => 0 | some (j,s) => (s : ℂ)*U j) *
    conj (match openPathColumnSource a μ r e with
      | none => 0 | some (l,t) => (t : ℂ)*U l) at h
  cases hc : openPathColumnSource a μ r c with
  | none =>
    rw [kernelNormalizedRowSecondMoment_eq_zero_of_noSource a d z μ r c e (Or.inl hc),hc] at h
    simpa using h.symm
  | some p =>
    rcases p with ⟨j,s⟩
    cases he : openPathColumnSource a μ r e with
    | none =>
      rw [kernelNormalizedRowSecondMoment_eq_zero_of_noSource a d z μ r c e (Or.inr he),he] at h
      simpa using h.symm
    | some q =>
      rcases q with ⟨l,t⟩
      rw [kernelNormalizedRowSecondMoment_of_sources a d z μ r c e j l s t hc he,
        kernelCofactorRowSecondMoment_projection z v _ _ r j l hS,hc,he] at h
      have hmask : (r ≠ (Fin.last n,d) ∧ OpenAdjacent r.1 j.1 ∧ OpenAdjacent r.1 l.1) ↔
          OpenAdjacent r.1 j.1 ∧ OpenAdjacent r.1 l.1 := ⟨And.right,fun hp ↦ ⟨hr,hp⟩⟩
      simp only [map_mul,Complex.conj_ofReal,hmask] at h
      let P := if OpenAdjacent r.1 j.1 ∧ OpenAdjacent r.1 l.1 then
        (if j=l then (1 : ℂ) else 0)-conj (v j)*v l/(openKernelNeighborMass v r.1 : ℂ) else 0
      change (s : ℂ)*(t : ℂ)*((entryVariance W : ℂ)*P + U j*conj (U l)) =
        M c e + (s : ℂ)*U j*((t : ℂ)*conj (U l)) at h
      change M c e = (s : ℂ)*(t : ℂ)*(entryVariance W : ℂ)*P
      linear_combination -h

/-- Distinguished and transverse rows use the same centered moment
whenever they belong to the same output block. -/
theorem kernelNormalizedCenteredMoment_eq_of_block_eq (a d : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (r t : Site W (n+1)) (hr : r ≠ (Fin.last n,d))
    (ht : t ≠ (Fin.last n,d)) (h : r.1=t.1) (hS : 0 < openKernelNeighborMass (alignedVector a μ) r.1) :
    kernelNormalizedCenteredMoment a d μ r = kernelNormalizedCenteredMoment a d μ t := by
  ext c e
  rw [kernelNormalizedCenteredMoment_formula a d z μ r c e hr hS,
    kernelNormalizedCenteredMoment_formula a d z μ t c e ht (h ▸ hS)]
  rw [openPathColumnSource_eq_of_block_eq a μ r t c h,
    openPathColumnSource_eq_of_block_eq a μ r t e h,h]

end NHBandPoisson
