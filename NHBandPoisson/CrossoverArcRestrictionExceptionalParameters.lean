module

public import NHBandPoisson.CrossoverArcRestrictionPencil

/-! At fixed source and matrix the exceptional interpolation parameters
are zeros of a single nonzero univariate resultant. -/

@[expose] public noncomputable section

open Set Polynomial Matrix MeasureTheory

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

private def crossoverArcRestrictionSymbolic
    (U V : Finset I) (A : Matrix I I ℂ) (H η : I→ℂ) (ε σ : ℂ) : (ℂ[X])[X] :=
  let G (i : I) : ℂ[X] := if i∈V then 1 else if i∈U then 1-X else 0
  let b (i : I) := Polynomial.C ε*(Polynomial.C (H i)*G i+Polynomial.C (σ*η i))
  crossoverWeightedPencilPolynomial U (A.map Polynomial.C+Matrix.diagonal b)
    (fun i ↦ -(Polynomial.C ε)*G i)

private theorem map_crossoverArcRestrictionSymbolic
    (U V : Finset I) (A : Matrix I I ℂ) (H η : I→ℂ) (ε σ s : ℂ) :
    (crossoverArcRestrictionSymbolic U V A H η ε σ).map (Polynomial.evalRingHom s)=
      crossoverArcRestrictionPencilPolynomial U V A H η ε s σ := by
  let E := Polynomial.evalRingHom s
  change (crossoverArcRestrictionSymbolic U V A H η ε σ).map E=_
  unfold crossoverArcRestrictionSymbolic crossoverArcRestrictionPencilPolynomial
  rw [map_crossoverWeightedPencilPolynomial]
  have hG (i : I) : E (if i∈V then 1 else if i∈U then 1-X else 0) =
      crossoverArcRestrictionWeight U V s i := by
    by_cases hi : i∈V <;> by_cases hu : i∈U <;>
      simp [hi,hu,E,crossoverArcRestrictionWeight]
  congr 1
  · ext i j
    simp only [Matrix.map_apply,Matrix.add_apply,map_add,map_mul]
    by_cases hij : i=j
    · subst j
      by_cases hi : i∈V <;> by_cases hu : i∈U <;>
        simp [E,crossoverArcRestrictionWeight,hi,hu]
    · simp [E,Matrix.diagonal_apply_ne _ hij]
  · funext i
    simp only [map_mul,map_neg,hG]
    simp [E]

private theorem resultant_arcRestriction_ne_zero_iff {p : ℂ[X]} {m : ℕ}
    (hp : p≠0) (hd : p.natDegree=m) :
    p.resultant p.derivative m (m-1)≠0 ↔ p.Separable := by
  have hd' : p.derivative.natDegree=m-1 := (Polynomial.natDegree_derivative _).trans (by rw [hd])
  rw [← hd',← hd]
  constructor
  · intro h
    by_contra hn
    exact h (Polynomial.resultant_eq_zero_iff.2 ⟨Or.inl hp,hn⟩)
  · exact Polynomial.resultant_ne_zero _ _

theorem finite_crossoverArcRestrictionPencilPolynomial_not_separable
    (U V : Finset I) (hVU : V⊆U) (A : Matrix I I ℂ) (H η : I→ℂ)
    (hη : ∀ i∉V, η i=0) {ε : ℂ} (hε : ε≠0)
    (hU : (A.submatrix (Subtype.val : (Uᶜ : Finset I)→I) Subtype.val).det≠0)
    (hV : (A.submatrix (Subtype.val : (Vᶜ : Finset I)→I) Subtype.val).det≠0)
    (σ : ℂ) (h₀ : (crossoverArcRestrictionPencilPolynomial U V A H η ε 0 σ).Separable) :
    {s : ℂ | ¬(crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).Separable}.Finite := by
  classical
  let P := crossoverArcRestrictionSymbolic U V A H η ε σ
  let R := P.resultant P.derivative U.card (U.card-1)
  have hEval (s : ℂ) :
      let p := crossoverArcRestrictionPencilPolynomial U V A H η ε s σ
      R.eval s=p.resultant p.derivative U.card (U.card-1) := by
    intro p
    have hMap : P.map (Polynomial.evalRingHom s)=p :=
      map_crossoverArcRestrictionSymbolic U V A H η ε σ s
    change (Polynomial.evalRingHom s) R=_
    unfold R
    rw [← hMap, Polynomial.derivative_map, Polynomial.resultant_map_map]
  have hEq (s : ℂ) (hs : s≠1) :
      R.eval s≠0 ↔ (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).Separable := by
    have ⟨hp,hd⟩ := crossoverArcRestrictionPencilPolynomial_nonzero_degree
      U V hVU A H η hη hε hU hV s σ
    rw [hEval s]
    exact resultant_arcRestriction_ne_zero_iff hp (by simpa only [ite_eq_right hs] using hd)
  have hR : R≠0 := by
    intro h
    exact ((hEq 0 zero_ne_one).mpr h₀) (by simp [h])
  refine ((Polynomial.finite_setOfPred_isRoot hR).insert 1).subset ?_
  intro s hs
  by_cases h : s=1
  · exact Or.inl h
  · right
    have hn : ¬R.eval s≠0 := fun h' ↦ hs ((hEq s h).mp h')
    exact not_ne_iff.mp hn

theorem ae_finite_crossoverArcRestrictionPencilPolynomial_not_separable {W l : ℕ} (hW : 0<W)
    (U V : Finset (Site W l)) (hVU : V⊆U) (H η : Site W l→ℂ)
    (hη : ∀ i∉V, η i=0) {ε : ℂ} (hε : ε≠0) (σ : ℂ) :
    ∀ᵐ A ∂matrixLaw W l,
      let S := {s : ℂ | ¬(crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).Separable}
      S.Finite ∧ (0:ℂ)∉S ∧ (1:ℂ)∉S := by
  let e (S : Finset (Site W l)) : (Sᶜ : Finset (Site W l)) ↪ Site W l := Function.Embedding.subtype _
  have hU := ae_ring_det_shift_submatrix_ne_zero hW (e U) 0
  have hV := ae_ring_det_shift_submatrix_ne_zero hW (e V) 0
  have h0 := ae_crossoverArcRestrictionPencilPolynomial_separable hW U V hVU H η hε 0 σ
  have h1 := ae_crossoverArcRestrictionPencilPolynomial_separable hW U V hVU H η hε 1 σ
  filter_upwards [hU,hV,h0,h1] with A hU hV h0 h1
  exact ⟨finite_crossoverArcRestrictionPencilPolynomial_not_separable U V hVU A H η hη hε
    (by simpa [e] using hU) (by simpa [e] using hV) σ h0,fun hs ↦ hs h0,fun hs ↦ hs h1⟩

end NHBandPoisson
