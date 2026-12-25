module

public import NHBandPoisson.PolynomialNull
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! The simple-spectrum assertion in Appendix A.1 for the periodic ensemble. -/

@[expose] public section

open MeasureTheory

namespace NHBandPoisson

private theorem assemble_injective (W ℓ : ℕ) :
    Function.Injective (assemble (W := W) (ℓ := ℓ)) := by
  intro x y h
  funext p
  simpa [assemble, p.property] using
    congrArg (fun A : BandMatrix W ℓ ↦ A p.val.1 p.val.2) h

theorem measurableEmbedding_assemble (W ℓ : ℕ) :
    MeasurableEmbedding (assemble (W := W) (ℓ := ℓ)) :=
  (continuous_assemble W ℓ).measurableEmbedding (assemble_injective W ℓ)

/-- The periodic band over the polynomial ring in its independent entries. -/
noncomputable def symbolicBandMatrix (W ℓ : ℕ) :
    Matrix (Site W ℓ) (Site W ℓ) (MvPolynomial (DirectedEntry W ℓ) ℂ) :=
  fun i j ↦ if h : Adjacent i.1 j.1 then MvPolynomial.X ⟨(i, j), h⟩ else 0

theorem symbolicBandMatrix_map_eval {W ℓ : ℕ} (x : DirectedEntry W ℓ → ℂ) :
    (symbolicBandMatrix W ℓ).map (MvPolynomial.eval x) = assemble x := by
  ext i j
  by_cases h : Adjacent i.1 j.1 <;> simp [symbolicBandMatrix, assemble, h]

/-- The resultant written with the degrees of the characteristic polynomial
and its derivative fixed, so it commutes with entry specialization. -/
noncomputable def spectralResultant {ι R : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing R] (A : Matrix ι ι R) : R :=
  A.charpoly.resultant A.charpoly.derivative (Fintype.card ι) (Fintype.card ι - 1)

theorem spectralResultant_map {ι R S : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]
    (A : Matrix ι ι R) (f : R →+* S) :
    spectralResultant (A.map f) = f (spectralResultant A) := by
  rw [spectralResultant, spectralResultant, A.charpoly_map f, Polynomial.derivative_map,
    Polynomial.resultant_map_map]

theorem spectralResultant_ne_zero_iff {ι : Type*}
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    spectralResultant A ≠ 0 ↔ A.charpoly.Separable := by
  have hdeg : A.charpoly.natDegree = Fintype.card ι := A.charpoly_natDegree_eq_dim
  have hd : A.charpoly.derivative.natDegree = Fintype.card ι - 1 :=
    (Polynomial.natDegree_derivative _).trans (congrArg (· - 1) hdeg)
  rw [spectralResultant, ← hd, ← hdeg]
  constructor
  · intro h
    by_contra hsep
    exact h (Polynomial.resultant_eq_zero_iff.2 ⟨Or.inl A.charpoly_monic.ne_zero, hsep⟩)
  · exact Polynomial.resultant_ne_zero _ _

private noncomputable def spectralResultantPolynomial (W ℓ : ℕ) :
    MvPolynomial (DirectedEntry W ℓ) ℂ :=
  spectralResultant (symbolicBandMatrix W ℓ)

private theorem spectralResultantPolynomial_eval {W ℓ : ℕ} (x : DirectedEntry W ℓ → ℂ) :
    MvPolynomial.eval x (spectralResultantPolynomial W ℓ) = spectralResultant (assemble x) := by
  rw [spectralResultantPolynomial, ← spectralResultant_map, symbolicBandMatrix_map_eval]

theorem diagonal_realizable {W ℓ : ℕ} (d : Site W ℓ → ℂ) :
    ∃ x : DirectedEntry W ℓ → ℂ, assemble x = Matrix.diagonal d := by
  refine ⟨fun p ↦ if p.val.1 = p.val.2 then d p.val.1 else 0, ?_⟩
  ext i j
  by_cases h : Adjacent i.1 j.1
  · simp [assemble, h, Matrix.diagonal_apply]
  · have hne : i ≠ j := fun he ↦ h (Or.inl (congrArg Prod.fst he))
    simp [assemble, h, hne]

private theorem spectralResultantPolynomial_ne_zero (W ℓ : ℕ) :
    spectralResultantPolynomial W ℓ ≠ 0 := by
  let e := Fintype.equivFin (Site W ℓ)
  let d : Site W ℓ → ℂ := fun i ↦ ((e i).val : ℂ)
  have hd : Function.Injective d := by
    intro i j h
    apply e.injective
    apply Fin.ext
    change ((e i).val : ℂ) = ((e j).val : ℂ) at h
    exact_mod_cast h
  obtain ⟨x, hx⟩ := diagonal_realizable d
  have hs : (Matrix.diagonal d).charpoly.Separable := by
    rw [Matrix.charpoly_diagonal, Polynomial.separable_prod_X_sub_C_iff]
    exact hd
  intro hzero
  apply (spectralResultant_ne_zero_iff _).2 hs
  rw [← hx, ← spectralResultantPolynomial_eval, hzero, map_zero]

/-- Almost every matrix in the Gaussian ring has a separable characteristic polynomial. -/
theorem ae_charpoly_separable {W ℓ : ℕ} (hW : 0 < W) :
    ∀ᵐ A ∂matrixLaw W ℓ, A.charpoly.Separable := by
  let : NullSingletonClass (entryLaw W) := entryLaw_nullSingletonClass hW
  rw [matrixLaw, (measurableEmbedding_assemble W ℓ).ae_map_iff]
  have h := ae_eval_ne_zero_pi (entryLaw W) (spectralResultantPolynomial W ℓ)
    (spectralResultantPolynomial_ne_zero W ℓ)
  filter_upwards [h] with x hx
  exact (spectralResultant_ne_zero_iff _).1 (by rwa [spectralResultantPolynomial_eval] at hx)

theorem ae_charpoly_roots_nodup {W ℓ : ℕ} (hW : 0 < W) :
    ∀ᵐ A ∂matrixLaw W ℓ, A.charpoly.roots.Nodup :=
  (ae_charpoly_separable hW).mono fun _ h ↦ Polynomial.nodup_roots h

end NHBandPoisson
