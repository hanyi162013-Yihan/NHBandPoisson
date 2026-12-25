module

public import NHBandPoisson.OpenIntervalConjugation

/-! On an event determined by the undirected bond sizes, selecting
two unit directions gives the same Green entry law as selecting
two coordinate directions. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate BigOperators

namespace NHBandPoisson

variable {W n r : ℕ}

theorem openBondEvent_directionInner_resolvent_ae_eq_comp (hW : 0<W) (z : ℂ)
    (S : Set (BandMatrix W (n+1))) (hS : IsOpenBondEvent S)
    (s : ℕ) (hr : s+r≤n+1) (b c : Fin r) (hbc : b≠c) (j : Fin W) (u v : Fin W → ℂ)
    (hu : directionLengthSq u=1) (hv : directionLengthSq v=1) :
    let ν := (openMatrixLaw W (n+1)).restrict S
    let R (A : BandMatrix W (n+1)) := (shiftedPrincipalSubmatrix (boxIntervalSiteEmbedding W s hr) z A)⁻¹
    ∃ T : BandMatrix W (n+1) → BandMatrix W (n+1), MeasurePreserving T ν ν ∧
      (fun A ↦ directionInner u (extractBlock (R A) b c*ᵥv)) =ᵐ[ν]
        (fun A ↦ R (T A) (b,j) (c,j)) := by
  intro ν R
  let e := boxIntervalSiteEmbedding W s hr
  let d := boxIntervalBlockEmbedding s hr
  obtain ⟨U,hU,_,hUr⟩ := exists_unitary_row j u hu
  obtain ⟨V,hV,_,hVr⟩ := exists_unitary_row j v hv
  have hN : d b≠d c := fun he ↦ hbc (d.injective he)
  let Q (a : Fin (n+1)) := if a=d b then U else if a=d c then V else 1
  have hQ (a : Fin (n+1)) : Q a*(Q a)ᴴ=1 := by
    unfold Q
    split
    · exact hU
    · split
      · exact hV
      · simp
  have hQb : Q (d b)=U := by simp [Q]
  have hQc : Q (d c)=V := by simp [Q,hN.symm]
  let T := blockConjugation Q
  have hT : MeasurePreserving T (openMatrixLaw W (n+1)) (openMatrixLaw W (n+1)) :=
    ⟨measurable_blockConjugation Q,openMatrixLaw_map_diagonalBlock_conjugation Q hQ⟩
  have hν : MeasurePreserving T ν ν :=
    hS.measurePreserving_restrict T hT (fun A ↦ openBondSquareProfile_blockConjugation A Q hQ)
  refine ⟨T,hν,?_⟩
  filter_upwards [ae_restrict_of_ae (ae_open_det_shift_submatrix_ne_zero hW e z)] with A hA
  have hR : R (T A)=blockConjugation (fun k ↦ Q (d k)) (R A) :=
    intervalResolvent_blockConjugation s hr Q hQ z A hA
  have h := extractBlock_blockConjugation (fun k ↦ Q (d k)) (R A) b c
  rw [hQb,hQc] at h
  have hE := congrArg (fun M : Matrix (Fin W) (Fin W) ℂ ↦ M j j) h
  rw [hR]
  change directionInner u (extractBlock (R A) b c*ᵥv)=
    extractBlock (blockConjugation (fun k ↦ Q (d k)) (R A)) b c j j
  rw [hE,twoSidedDirection_eq_unitaryEntry j u v U V hUr hVr]

end NHBandPoisson
