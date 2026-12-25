module

public import NHBandPoisson.CrossoverArcPencilRegularity
public import NHBandPoisson.Eigenvalues

/-! The actual block-arc pencil in Proposition 19.2 has exactly
one root per active coordinate, counted with multiplicity. -/

@[expose] public noncomputable section

open Matrix Polynomial MeasureTheory

namespace NHBandPoisson

def crossoverRingArcPencilPolynomial {W l : ℕ} (arc : Finset (Fin l))
    (A : BandMatrix W l) (a : Fin l→ℂ) (ε : ℂ) : ℂ[X] :=
  crossoverArcPencilPolynomial (arc.product (Finset.univ : Finset (Fin W)))
    (A+Matrix.diagonal (fun i : Site W l ↦ -ε*a i.1)) ε

theorem eval_crossoverRingArcPencilPolynomial {W l : ℕ} (arc : Finset (Fin l))
    (A : BandMatrix W l) (a : Fin l→ℂ) (ε u : ℂ) :
    (crossoverRingArcPencilPolynomial arc A a ε).eval u=
      (A-ε • Matrix.diagonal (fun i : Site W l ↦ a i.1+if i.1∈arc then u else 0)).det := by
  unfold crossoverRingArcPencilPolynomial
  rw [eval_crossoverArcPencilPolynomial]
  congr 1
  ext i j
  by_cases hij : i=j
  · subst j
    by_cases hi : i.1∈arc <;> simp [Matrix.sub_apply,hi] <;> ring
  · simp [Matrix.sub_apply,Matrix.diagonal_apply_ne _ hij]

theorem ae_crossoverRingArcPencil_roots {W l : ℕ} (hW : 0<W)
    (arc : Finset (Fin l)) (a : Fin l→ℂ) {ε : ℂ} (hε : ε≠0) :
    ∀ᵐ A ∂matrixLaw W l,
      let p := crossoverRingArcPencilPolynomial arc A a ε
      p.roots.Nodup ∧ p.roots.card=W*arc.card := by
  let S := arc.product (Finset.univ : Finset (Fin W))
  have h := ae_crossoverWeightedPencilPolynomial_degree_separable hW S
    (fun i ↦ -ε*a i.1) (fun _ ↦ -ε) (fun _ _ ↦ neg_ne_zero.mpr hε)
  filter_upwards [h] with A hA
  intro p
  have hp : p.Separable := hA.2
  have hDegree : p.natDegree=S.card := hA.1
  refine ⟨Polynomial.nodup_roots hp,?_⟩
  rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots,hDegree]
  simp [S,Nat.mul_comm]

end NHBandPoisson
