module

public import NHBandPoisson.CrossoverArcRestrictionRims
public import NHBandPoisson.CrossoverArcShiftedCountKernel

/-! The endpoint cofactor traces recover the actual spectral window counts
used in the full-ring and independent-arc comparisons. -/

@[expose] public noncomputable section

open Matrix Polynomial Set
open scoped BigOperators

namespace NHBandPoisson

variable {W L : ℕ}
local notation "I" => Site W L
local notation "M" => BandMatrix W L

theorem crossoverArcEndpointPencil_eq_ring
    (S : Finset (Fin L)) (X : M) (H : Fin L→ℂ) (ε : ℂ) :
    let U := S.product (Finset.univ : Finset (Fin W))
    crossoverArcRestrictionPencilPolynomial U U X (fun i ↦ H i.1) 0 ε 0 0 =
      crossoverRingArcPencilPolynomial S X (fun i ↦ -(if i∈S then H i else 0)) ε := by
  intro U
  apply Polynomial.funext
  intro z
  rw [eval_crossoverArcRestrictionPencilPolynomial U U (Finset.Subset.refl _),
    eval_crossoverRingArcPencilPolynomial]
  congr 1
  ext i j
  by_cases hij : i=j
  · subst j
    have hG : crossoverArcRestrictionWeight U U 0 i=(if i.1∈S then 1 else 0) := by
      rw [crossoverArcRestrictionWeight_zero U U (Finset.Subset.refl _)]
      simp [crossoverArcSiteIndicator,U]
    by_cases hi : i.1∈S <;>
      simp [crossoverArcRestrictionMatrix,hG,hi,Matrix.sub_apply] <;> ring
  · simp [crossoverArcRestrictionMatrix,Matrix.diagonal_apply_ne _ hij,Matrix.sub_apply]

theorem crossoverArcEndpointPencil_eq_shifted_of_const
    (S : Finset (Fin L)) (X : M) (H : Fin L→ℂ) (ε t : ℂ) (hH : ∀ i∈S,H i=t) :
    let U := S.product (Finset.univ : Finset (Fin W))
    crossoverArcRestrictionPencilPolynomial U U X (fun i ↦ H i.1) 0 ε 0 0 =
      crossoverRingArcPencilPolynomial S (crossoverArcAddGaussianShift S (ε*t,X)) 0 ε := by
  intro U
  rw [crossoverArcEndpointPencil_eq_ring,crossoverRingArcPencilPolynomial_shiftProfile]
  congr 1
  funext i
  by_cases hi : i∈S
  · simp [hi,hH i hi]
  · simp [hi]

theorem crossoverArcEndpointTrace_indicator_window_eq_count
    (S : Finset (Fin L)) (X : M) (H : Fin L→ℂ) (ε : ℂ) (D : Set ℂ)
    (hp : (crossoverRingArcPencilPolynomial S X (fun i ↦ -(if i∈S then H i else 0)) ε).Separable) :
    let U := S.product (Finset.univ : Finset (Fin W))
    crossoverArcEndpointTrace U X (fun i ↦ H i.1) (crossoverArcSiteIndicator U) ε
      (D.indicator (fun _ ↦ 1)) =
      (crossoverArcWindowEquationCount S X (fun i ↦ -(if i∈S then H i else 0)) ε D:ℂ) := by
  classical
  intro U
  have hP := crossoverArcEndpointPencil_eq_ring S X H ε
  have hSep : (crossoverArcRestrictionPencilPolynomial U U X (fun i ↦ H i.1) 0 ε 0 0).Separable := hP.symm ▸ hp
  rw [crossoverArcEndpointTrace_indicator _ _ _ _ _ hSep,hP,
    crossoverArcWindowEquationCount_eq_windowRoots_card _ _ _ _ _ hp.ne_zero]
  simp only [crossoverArcWindowRoots,Set.indicator,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem crossoverArcEndpointTrace_indicator_window_eq_shiftedCount
    (S : Finset (Fin L)) (X : M) (H : Fin L→ℂ) (ε t : ℂ) (hH : ∀ i∈S,H i=t) (D : Set ℂ)
    (hp : (crossoverRingArcPencilPolynomial S (crossoverArcAddGaussianShift S (ε*t,X)) 0 ε).Separable) :
    let U := S.product (Finset.univ : Finset (Fin W))
    crossoverArcEndpointTrace U X (fun i ↦ H i.1) (crossoverArcSiteIndicator U) ε
      (D.indicator (fun _ ↦ 1)) = (crossoverArcShiftedWindowCount S 0 ε D (X,t):ℂ) := by
  intro U
  have hP := (crossoverArcEndpointPencil_eq_ring S X H ε).symm.trans
    (crossoverArcEndpointPencil_eq_shifted_of_const S X H ε t hH)
  rw [crossoverArcEndpointTrace_indicator_window_eq_count _ _ _ _ _ (hP.symm ▸ hp)]
  unfold crossoverArcShiftedWindowCount crossoverArcWindowEquationCount
  rw [hP]

end NHBandPoisson
