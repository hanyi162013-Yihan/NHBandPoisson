module

public import NHBandPoisson.CrossoverArcPencilRegularity
public import NHBandPoisson.BoxSpectralMinors

/-! The interpolating pencil used for the cofactor trace has no
identically zero spectral fibre. The assertion holds simultaneously
over all interpolation and source parameters. -/

@[expose] public noncomputable section

open Matrix Polynomial MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

def crossoverArcRestrictionWeight (U V : Finset I) (s : ℂ) (i : I) : ℂ :=
  if i∈V then 1 else if i∈U then 1-s else 0

def crossoverArcRestrictionPencilPolynomial (U V : Finset I) (A : Matrix I I ℂ)
    (H η : I→ℂ) (ε s σ : ℂ) : ℂ[X] :=
  let G := crossoverArcRestrictionWeight U V s
  let b (i : I) := ε*(H i*G i+σ*η i)
  crossoverWeightedPencilPolynomial U (A+Matrix.diagonal b) (fun i ↦ -ε*G i)

private theorem crossoverArcRestrictionPencilPolynomial_at_one
    (U V : Finset I) (hVU : V⊆U) (A : Matrix I I ℂ) (H η : I→ℂ) (ε σ : ℂ) :
    crossoverArcRestrictionPencilPolynomial U V A H η ε 1 σ=
      crossoverArcPencilPolynomial V
        (A+Matrix.diagonal fun i ↦ ε*(H i*(if i∈V then 1 else 0)+σ*η i)) ε := by
  have hG (i : I) : crossoverArcRestrictionWeight U V 1 i=(if i∈V then 1 else 0) := by
    by_cases hi : i∈V <;> by_cases hj : i∈U <;> simp [crossoverArcRestrictionWeight,hi,hj]
  unfold crossoverArcRestrictionPencilPolynomial crossoverArcPencilPolynomial
    crossoverWeightedPencilPolynomial
  have hWeight : (fun i : I ↦ if i∈U then Polynomial.C (-ε*(if i∈V then 1 else 0))*X else 0)=
      (fun i : I ↦ if i∈V then Polynomial.C (-ε)*X else 0) := by
    funext i
    by_cases hi : i∈V
    · simp [hi,hVU hi]
    · by_cases hj : i∈U <;> simp [hi,hj]
  simp only [hG,hWeight]

private theorem submatrix_add_diagonal_compl_eq (A : Matrix I I ℂ) (S : Finset I) (b : I→ℂ)
    (hb : ∀ i∉S, b i=0) :
    (A+Matrix.diagonal b).submatrix (Subtype.val : (Sᶜ : Finset I)→I)
      (Subtype.val : (Sᶜ : Finset I)→I)=
      A.submatrix (Subtype.val : (Sᶜ : Finset I)→I) (Subtype.val : (Sᶜ : Finset I)→I) := by
  ext i j
  have hi : i.val∉S := Finset.mem_compl.mp i.property
  simp [Matrix.submatrix_apply,Matrix.add_apply,Matrix.diagonal_apply,hb _ hi]

theorem crossoverArcRestrictionPencilPolynomial_nonzero_degree
    (U V : Finset I) (hVU : V⊆U) (A : Matrix I I ℂ) (H η : I→ℂ)
    (hη : ∀ i∉V, η i=0) {ε : ℂ} (hε : ε≠0)
    (hU : (A.submatrix (Subtype.val : (Uᶜ : Finset I)→I) Subtype.val).det≠0)
    (hV : (A.submatrix (Subtype.val : (Vᶜ : Finset I)→I) Subtype.val).det≠0)
    (s σ : ℂ) :
    let p := crossoverArcRestrictionPencilPolynomial U V A H η ε s σ
    p≠0 ∧ p.natDegree=(if s=1 then V.card else U.card) := by
  intro p
  by_cases hs : s=1
  · subst s
    let b (i : I) := ε*(H i*(if i∈V then 1 else 0)+σ*η i)
    have hA : (A+Matrix.diagonal b).submatrix (Subtype.val : (Vᶜ : Finset I)→I)
        (Subtype.val : (Vᶜ : Finset I)→I)=
        A.submatrix (Subtype.val : (Vᶜ : Finset I)→I) (Subtype.val : (Vᶜ : Finset I)→I) :=
      submatrix_add_diagonal_compl_eq A V b (by intro i hi; simp [b,hi,hη i hi])
    have hp : p=crossoverArcPencilPolynomial V (A+Matrix.diagonal b) ε :=
      crossoverArcRestrictionPencilPolynomial_at_one U V hVU A H η ε σ
    have hCoeff : p.coeff V.card≠0 := by
      rw [hp,coeff_crossoverArcPencilPolynomial_card,hA]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hε)) hV
    refine ⟨fun h ↦ hCoeff (by simp [h]),?_⟩
    rw [hp,ite_eq_left rfl]
    exact natDegree_crossoverArcPencilPolynomial V _ hε (hA.symm ▸ hV)
  · let G := crossoverArcRestrictionWeight U V s
    let b (i : I) := ε*(H i*G i+σ*η i)
    let d (i : I) := -ε*G i
    have hA : (A+Matrix.diagonal b).submatrix (Subtype.val : (Uᶜ : Finset I)→I)
        (Subtype.val : (Uᶜ : Finset I)→I)=
        A.submatrix (Subtype.val : (Uᶜ : Finset I)→I) (Subtype.val : (Uᶜ : Finset I)→I) := by
      apply submatrix_add_diagonal_compl_eq
      intro i hi
      have hj : i∉V := fun h ↦ hi (hVU h)
      simp [b,G,crossoverArcRestrictionWeight,hi,hj,hη i hj]
    have hd (i : I) (hi : i∈U) : d i≠0 := by
      apply mul_ne_zero (neg_ne_zero.mpr hε)
      by_cases hj : i∈V
      · simp [G,crossoverArcRestrictionWeight,hj]
      · simp [G,crossoverArcRestrictionWeight,hi,hj,sub_ne_zero.mpr (Ne.symm hs)]
    have hp : p=crossoverWeightedPencilPolynomial U (A+Matrix.diagonal b) d := rfl
    have hCoeff : p.coeff U.card≠0 := by
      rw [hp,coeff_crossoverWeightedPencilPolynomial_card,hA]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr hd) hU
    refine ⟨fun h ↦ hCoeff (by simp [h]),?_⟩
    rw [hp,ite_eq_right hs]
    exact natDegree_crossoverWeightedPencilPolynomial U _ d hd (hA.symm ▸ hU)

theorem ae_crossoverArcRestrictionPencilPolynomial_nonzero_degree {W l : ℕ} (hW : 0<W)
    (U V : Finset (Site W l)) (hVU : V⊆U) (H η : Site W l→ℂ)
    (hη : ∀ i∉V, η i=0) {ε : ℂ} (hε : ε≠0) :
    ∀ᵐ A ∂matrixLaw W l, ∀ s σ : ℂ,
      let p := crossoverArcRestrictionPencilPolynomial U V A H η ε s σ
      p≠0 ∧ p.natDegree=(if s=1 then V.card else U.card) := by
  let e (S : Finset (Site W l)) : (Sᶜ : Finset (Site W l)) ↪ Site W l :=
    Function.Embedding.subtype _
  have hU := ae_ring_det_shift_submatrix_ne_zero hW (e U) 0
  have hV := ae_ring_det_shift_submatrix_ne_zero hW (e V) 0
  filter_upwards [hU,hV] with A hU hV
  exact crossoverArcRestrictionPencilPolynomial_nonzero_degree U V hVU A H η hη hε
    (by simpa [e] using hU) (by simpa [e] using hV)

theorem ae_crossoverArcRestrictionPencilPolynomial_separable {W l : ℕ} (hW : 0<W)
    (U V : Finset (Site W l)) (hVU : V⊆U) (H η : Site W l→ℂ)
    {ε : ℂ} (hε : ε≠0) (s σ : ℂ) :
    ∀ᵐ A ∂matrixLaw W l, (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).Separable := by
  by_cases hs : s=1
  · subst s
    let b (i : Site W l) := ε*(H i*(if i∈V then 1 else 0)+σ*η i)
    have h := ae_crossoverWeightedPencilPolynomial_degree_separable hW V b (fun _ ↦ -ε)
      (fun _ _ ↦ neg_ne_zero.mpr hε)
    filter_upwards [h] with A hA
    rw [crossoverArcRestrictionPencilPolynomial_at_one U V hVU]
    exact hA.2
  · let G := crossoverArcRestrictionWeight U V s
    let b (i : Site W l) := ε*(H i*G i+σ*η i)
    have h := ae_crossoverWeightedPencilPolynomial_degree_separable hW U b (fun i ↦ -ε*G i)
      (fun i hi ↦ mul_ne_zero (neg_ne_zero.mpr hε) (by
        by_cases hj : i∈V <;> simp [G,crossoverArcRestrictionWeight,hi,hj,sub_ne_zero.mpr (Ne.symm hs)]))
    exact h.mono fun A hA ↦ hA.2

end NHBandPoisson
