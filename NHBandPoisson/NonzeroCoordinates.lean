module

public import NHBandPoisson.CyclicWitness
public import NHBandPoisson.Disintegration

/-! The principal-minor resultants in Appendix A.1 and positivity of the
block masses under the periodic eigenpair intensity. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

private noncomputable def minorResultant {R : Type*} [CommRing R]
    (A : Matrix (Site W ℓ) (Site W ℓ) R) (i : Site W ℓ) : R :=
  A.charpoly.resultant (A.submatrix (Subtype.val : DeletedSite i → Site W ℓ) Subtype.val).charpoly
    (Fintype.card (Site W ℓ)) (Fintype.card (DeletedSite i))

private theorem minorResultant_map {R S : Type*} [CommRing R] [CommRing S]
    (A : Matrix (Site W ℓ) (Site W ℓ) R) (f : R →+* S) (i : Site W ℓ) :
    minorResultant (A.map f) i = f (minorResultant A i) := by
  let B : Matrix (DeletedSite i) (DeletedSite i) R :=
    A.submatrix Subtype.val Subtype.val
  have hm : (A.map f).submatrix (Subtype.val : DeletedSite i → Site W ℓ)
      (Subtype.val : DeletedSite i → Site W ℓ) =
      B.map f := rfl
  rw [minorResultant, minorResultant, A.charpoly_map f, hm, B.charpoly_map f,
    Polynomial.resultant_map_map]

private theorem minorResultant_ne_zero_iff (A : BandMatrix W ℓ) (i : Site W ℓ) :
    minorResultant A i ≠ 0 ↔ IsCoprime A.charpoly (principalMinor A i).charpoly := by
  unfold minorResultant
  have h₁ := A.charpoly_natDegree_eq_dim
  have h₂ := (principalMinor A i).charpoly_natDegree_eq_dim
  change A.charpoly.resultant (principalMinor A i).charpoly
    (Fintype.card (Site W ℓ)) (Fintype.card (DeletedSite i)) ≠ 0 ↔ _
  rw [← h₁, ← h₂]
  constructor
  · intro h
    by_contra hnc
    exact h (Polynomial.resultant_eq_zero_iff.2 ⟨Or.inl A.charpoly_monic.ne_zero, hnc⟩)
  · exact Polynomial.resultant_ne_zero _ _

/-- A single supported matrix with disjoint full and minor spectra
certifies the almost sure property for each given principal minor. -/
theorem ae_charpoly_coprime_principalMinors_of_witness {E : Type*} [Fintype E]
    (hW : 0<W) {A : (E → ℂ) → BandMatrix W ℓ} (hA : MeasurableEmbedding A)
    (S : Matrix (Site W ℓ) (Site W ℓ) (MvPolynomial E ℂ))
    (hEval : ∀ x, S.map (MvPolynomial.eval x) = A x)
    (hWitness : ∀ i, ∃ x, IsCoprime (A x).charpoly (principalMinor (A x) i).charpoly) :
    ∀ᵐ A' ∂(Measure.pi (fun _ : E ↦ entryLaw W)).map A,
      ∀ i, IsCoprime A'.charpoly (principalMinor A' i).charpoly := by
  let : NullSingletonClass (entryLaw W) := entryLaw_nullSingletonClass hW
  rw [hA.ae_map_iff,ae_all_iff]
  intro i
  let p := minorResultant S i
  have hpEval (x : E → ℂ) : MvPolynomial.eval x p = minorResultant (A x) i := by
    rw [← hEval x,minorResultant_map]
  have hp : p≠0 := by
    obtain ⟨x,hx⟩ := hWitness i
    intro h0
    apply (minorResultant_ne_zero_iff _ _).2 hx
    rw [← hpEval,h0,map_zero]
  filter_upwards [ae_eval_ne_zero_pi (entryLaw W) p hp] with x hx
  exact (minorResultant_ne_zero_iff _ _).1 (by rwa [hpEval] at hx)

/-- Almost surely, a matrix and each of its one-site principal minors have
disjoint spectra. -/
theorem ae_charpoly_coprime_principalMinors (hW : 0 < W) (hℓ : 4 ≤ ℓ) :
    ∀ᵐ A ∂matrixLaw W ℓ, ∀ i, IsCoprime A.charpoly (principalMinor A i).charpoly := by
  refine ae_charpoly_coprime_principalMinors_of_witness hW
    (measurableEmbedding_assemble W ℓ) (symbolicBandMatrix W ℓ) symbolicBandMatrix_map_eval ?_
  intro i
  obtain ⟨x,hx⟩ := cyclicShift_realizable hℓ (W := W)
  exact ⟨x,hx.symm ▸ cyclicShift_charpoly_coprime_principalMinor i⟩

theorem unit_rightEigenpair_coord_ne_zero_of_coprime {A : BandMatrix W ℓ}
    {z : ℂ} {v : BandVector W ℓ} {i : Site W ℓ}
    (hc : IsCoprime A.charpoly (principalMinor A i).charpoly)
    (hv : totalMass v = 1) (he : RightEigenpair A z v) :
    v i ≠ 0 := by
  intro hi
  let w : DeletedSite i → ℂ := fun j ↦ v j.val
  have hw₀ : w ≠ 0 := by
    intro hzero
    have hzero' := extendAtZero_restrict hi
    change extendAtZero i w = v at hzero'
    rw [hzero] at hzero'
    have hzExt : extendAtZero i 0 = (0 : BandVector W ℓ) := by
      funext j
      simp [extendAtZero]
    rw [← hzero', hzExt] at hv
    simp [totalMass, blockMass] at hv
  have hw : Module.End.HasEigenvector (principalMinor A i).mulVecLin z w := by
    refine ⟨Module.End.mem_eigenspace_iff.2 ?_, hw₀⟩
    funext j
    change (principalMinor A i *ᵥ w) j = z * v j.val
    rw [principalMinor_mulVec, show extendAtZero i w = v from extendAtZero_restrict hi]
    exact congrFun he j.val
  have hminor : (principalMinor A i).charpoly.IsRoot z := by
    have hroot := (Module.End.hasEigenvalue_iff_isRoot_charpoly
      (principalMinor A i).mulVecLin z).1 (Module.End.hasEigenvalue_of_hasEigenvector hw)
    simpa only [Matrix.charpoly_mulVecLin] using hroot
  have hroot := (exists_unit_rightEigenpair_iff_isRoot A z).1 ⟨v, hv, he⟩
  have h := (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).1 hc z
  simp only [Polynomial.coe_aeval_eq_eval] at h
  exact h.elim (fun hp ↦ hp hroot) (fun hp ↦ hp hminor)

/-- Almost surely every coordinate of every unit right eigenvector is nonzero. -/
theorem ae_unit_rightEigenpair_coords_ne_zero (hW : 0 < W) (hℓ : 4 ≤ ℓ) :
    ∀ᵐ A ∂matrixLaw W ℓ, ∀ z v, totalMass v = 1 → RightEigenpair A z v → ∀ i, v i ≠ 0 :=
  (ae_charpoly_coprime_principalMinors hW hℓ).mono fun _ h _ _ hv he i ↦
    unit_rightEigenpair_coord_ne_zero_of_coprime (h i) hv he

end NHBandPoisson
