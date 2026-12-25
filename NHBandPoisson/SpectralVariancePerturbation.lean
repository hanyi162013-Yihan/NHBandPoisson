module

public import NHBandPoisson.SpectralLowerMoment

/-! A common rank-one change in the spectral column has an affine
mixed determinant. Its coefficient is the weighted cofactor moment. -/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def spectralDeletionMoments (M : I → Matrix I I ℂ) (r c : I)
    (i : {k : I // k≠r}) : Matrix {k : I // k≠r} {k : I // k≠r} ℂ :=
  let e (j : {k : I // k≠r}) := Equiv.swap r c j.val
  (M i.val).submatrix e e

omit [Fintype I] in
theorem spectralDeletionMoments_add_coordinate (M : I → Matrix I I ℂ) (r c : I)
    (d : I → ℂ) :
    spectralDeletionMoments (fun i ↦ M i+coordinateMoment c (d i)) r c=spectralDeletionMoments M r c := by
  funext i
  apply Matrix.ext
  intro j k
  have he (x : {k : I // k≠r}) : Equiv.swap r c x.val≠c := by
    intro h
    apply x.property
    exact (Equiv.swap r c).injective (h.trans (Equiv.swap_apply_left r c).symm)
  simp [spectralDeletionMoments,coordinateMoment,he]

theorem determinantMoment_update_spectral_general (M : I → Matrix I I ℂ) (r c : I) (d : ℂ) :
    determinantMoment (Function.update M r (coordinateMoment c d))=
      d*determinantMoment (spectralDeletionMoments M r c) := by
  let e : Equiv.Perm I := Equiv.swap r c
  let S (i : I) := (M i).submatrix e e
  have hE : (coordinateMoment c d).submatrix e e=coordinateMoment r d := by
    apply Matrix.ext
    intro i j
    have h (k : I) : e k=c↔k=r := by rw [← show e r=c from Equiv.swap_apply_left r c,e.injective.eq_iff]
    simp [coordinateMoment,h]
  have hU : (fun i ↦ ((Function.update M r (coordinateMoment c d)) i).submatrix e e)=
      Function.update S r (coordinateMoment r d) := by
    funext i
    by_cases hi : i=r
    · subst i
      simp only [Function.update_self,hE]
    · simp only [Function.update_of_ne hi,S]
  rw [← determinantMoment_permute_cols _ e,hU,determinantMoment_update_coordinate]
  rfl

theorem determinantMoment_spectralPerturbation_eq (M : I → Matrix I I ℂ) (c : I) (d : I → ℂ) :
    determinantMoment (fun i ↦ M i+coordinateMoment c (d i))=
      determinantMoment M+∑ i, d i*determinantMoment (spectralDeletionMoments M i c) := by
  let v : I → ℂ := Pi.single c 1
  have hv (a : ℂ) : a • Matrix.vecMulVec v v=coordinateMoment c a := by
    apply Matrix.ext
    intro j k
    by_cases hj : j=c <;> by_cases hk : k=c <;>
      simp [v,hj,hk,coordinateMoment,Matrix.vecMulVec_apply]
  have hP : (fun i ↦ M i+coordinateMoment c (d i))=spreadRows M Finset.univ (Matrix.vecMulVec v v) d := by
    funext i
    simp [spreadRows,hv]
  rw [hP,determinantMoment_spreadRows,
    show Matrix.vecMulVec v v=coordinateMoment c 1 by simpa only [one_smul] using hv 1]
  simp only [determinantMoment_update_spectral_general,one_mul]

theorem weighted_spectralDeletion_le_of_nonneg_compensatedMoment
    (M : I → Matrix I I ℂ) (c : I) (γ : I → ℝ)
    (h : 0≤(determinantMoment (fun i ↦ M i-coordinateMoment c (γ i:ℂ))).re) :
    (∑ i, γ i*(determinantMoment (spectralDeletionMoments M i c)).re)≤(determinantMoment M).re := by
  let B (i : I) := M i-coordinateMoment c (γ i:ℂ)
  have hB : (fun i ↦ B i+coordinateMoment c (γ i:ℂ))=M := by
    funext i
    simp [B]
  have hMinor (i : I) : spectralDeletionMoments B i c=spectralDeletionMoments M i c := by
    have hi := spectralDeletionMoments_add_coordinate B i c (fun j ↦ (γ j:ℂ))
    rw [hB] at hi
    exact hi.symm
  have hEq := determinantMoment_spectralPerturbation_eq B c (fun i ↦ (γ i:ℂ))
  rw [hB] at hEq
  simp_rw [hMinor] at hEq
  rw [hEq,Complex.add_re,Complex.re_sum]
  simpa only [Complex.re_ofReal_mul] using le_add_of_nonneg_left h

end NHBandPoisson
