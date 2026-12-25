module

public import NHBandPoisson.CrossoverArcPencilPolynomial
public import NHBandPoisson.SimpleSpectrum

/-! The arc pencil has simple roots at fixed interpolation parameters
in the actual periodic Gaussian band. The resultant is written at a
fixed degree so it commutes with the Gaussian entry specialization. -/

@[expose] public noncomputable section

open Matrix Polynomial MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

private def crossoverPencilResultant {K : Type*} [CommRing K] (m : ℕ) (p : K[X]) : K :=
  p.resultant p.derivative m (m-1)

private theorem map_crossoverPencilResultant {K K' : Type*} [CommRing K] [CommRing K']
    (f : K→+*K') (m : ℕ) (p : K[X]) :
    f (crossoverPencilResultant m p)=crossoverPencilResultant m (p.map f) := by
  rw [crossoverPencilResultant,crossoverPencilResultant,Polynomial.derivative_map,
    Polynomial.resultant_map_map]

private theorem crossoverPencilResultant_ne_zero_iff (m : ℕ) (p : ℂ[X])
    (hp : p≠0) (hm : p.natDegree=m) :
    crossoverPencilResultant m p≠0 ↔ p.Separable := by
  have hd : p.derivative.natDegree=m-1 := (Polynomial.natDegree_derivative _).trans (by rw [hm])
  rw [crossoverPencilResultant,← hd,← hm]
  constructor
  · intro h
    by_contra hsep
    exact h (Polynomial.resultant_eq_zero_iff.2 ⟨Or.inl hp,hsep⟩)
  · exact Polynomial.resultant_ne_zero _ _

private theorem crossoverWeightedPencil_diagonal (I : Type*) [Fintype I] [DecidableEq I]
    (S : Finset I) (v r : I→ℂ) :
    let d (i : I) := if i∈S then -v i*r i else 1
    crossoverWeightedPencilPolynomial S (Matrix.diagonal d) v=
      Polynomial.C (∏ i∈S, v i)*∏ i∈S, (X-Polynomial.C (r i)) := by
  intro d
  have hm : (Matrix.diagonal d).map Polynomial.C+
      Matrix.diagonal (fun i ↦ if i∈S then Polynomial.C (v i)*X else 0)=
      Matrix.diagonal fun i ↦ if i∈S then Polynomial.C (v i)*(X-Polynomial.C (r i)) else 1 := by
    apply Matrix.ext
    intro i j
    by_cases h : i=j
    · subst j
      by_cases hi : i∈S <;> simp [d,hi] <;> ring
    · simp [Matrix.diagonal_apply_ne _ h]
  unfold crossoverWeightedPencilPolynomial
  rw [hm,Matrix.det_diagonal,Finset.prod_ite_mem,Finset.univ_inter,Finset.prod_mul_distrib,map_prod]

private theorem crossoverWeightedPencil_coeff_diagonal_ne_zero
    {I : Type*} [Fintype I] [DecidableEq I] (S : Finset I) (v r : I→ℂ)
    (hv : ∀ i∈S, v i≠0) :
    let d (i : I) := if i∈S then -v i*r i else 1
    (crossoverWeightedPencilPolynomial S (Matrix.diagonal d) v).coeff S.card≠0 := by
  intro d
  rw [coeff_crossoverWeightedPencilPolynomial_card]
  have hD : (Matrix.diagonal d).submatrix (Subtype.val : (Sᶜ : Finset I)→I)
      (Subtype.val : (Sᶜ : Finset I)→I)=1 := by
    ext i j
    have hi : i.val∉S := Finset.mem_compl.mp i.property
    simp [Matrix.submatrix_apply,Matrix.diagonal_apply,Matrix.one_apply,Subtype.val_injective.eq_iff,d,hi]
  rw [hD,Matrix.det_one,mul_one]
  exact Finset.prod_ne_zero_iff.mpr hv

set_option maxHeartbeats 1300000 in
theorem ae_crossoverWeightedPencilPolynomial_degree_separable {W l : ℕ} (hW : 0<W)
    (S : Finset (Site W l)) (b v : Site W l→ℂ) (hv : ∀ i∈S, v i≠0) :
    ∀ᵐ A ∂matrixLaw W l,
      (crossoverWeightedPencilPolynomial S (A+Matrix.diagonal b) v).natDegree=S.card ∧
      (crossoverWeightedPencilPolynomial S (A+Matrix.diagonal b) v).Separable := by
  let : NullSingletonClass (entryLaw W) := entryLaw_nullSingletonClass hW
  let E := DirectedEntry W l
  let P := crossoverWeightedPencilPolynomial S
    (symbolicBandMatrix W l+Matrix.diagonal (fun i ↦ MvPolynomial.C (b i)))
    (fun i ↦ MvPolynomial.C (v i))
  let Q := P.coeff S.card
  let R := crossoverPencilResultant S.card P
  let p (A : BandMatrix W l) := crossoverWeightedPencilPolynomial S (A+Matrix.diagonal b) v
  have hMap (x : E→ℂ) : P.map (MvPolynomial.eval x)=p (assemble x) := by
    unfold P p
    rw [map_crossoverWeightedPencilPolynomial]
    simp only [MvPolynomial.eval_C]
    congr 1
    ext i j
    simp only [Matrix.map_apply,Matrix.add_apply,map_add]
    have h := congrArg (fun M : BandMatrix W l ↦ M i j) (symbolicBandMatrix_map_eval x)
    change MvPolynomial.eval x (symbolicBandMatrix W l i j)=assemble x i j at h
    rw [h]
    by_cases h : i=j
    · subst j; simp
    · simp [Matrix.diagonal_apply_ne _ h]
  have hQ (x : E→ℂ) : MvPolynomial.eval x Q=(p (assemble x)).coeff S.card := by
    unfold Q
    rw [← Polynomial.coeff_map,hMap]
  have hR (x : E→ℂ) : MvPolynomial.eval x R=crossoverPencilResultant S.card (p (assemble x)) := by
    unfold R
    rw [map_crossoverPencilResultant,hMap]
  let e := Fintype.equivFin (Site W l)
  let r (i : Site W l) : ℂ := ((e i).val:ℂ)
  have hr : Function.Injective r := by
    intro i j h
    apply e.injective
    apply Fin.ext
    change ((e i).val:ℂ)=((e j).val:ℂ) at h
    exact_mod_cast h
  let d (i : Site W l) := if i∈S then -v i*r i else 1
  obtain ⟨x,hx⟩ := diagonal_realizable (fun i ↦ d i-b i)
  have hD : assemble x+Matrix.diagonal b=Matrix.diagonal d := by
    rw [hx]
    ext i j
    by_cases h : i=j <;> simp [Matrix.diagonal_apply,h]
  have hPin : p (assemble x)=crossoverWeightedPencilPolynomial S (Matrix.diagonal d) v := by
    unfold p
    rw [hD]
  have hxQ : (p (assemble x)).coeff S.card≠0 := by
    rw [hPin]
    exact crossoverWeightedPencil_coeff_diagonal_ne_zero S v r hv
  have hxDeg : (p (assemble x)).natDegree=S.card :=
    le_antisymm (natDegree_crossoverWeightedPencilPolynomial_le _ _ _) (Polynomial.le_natDegree_of_ne_zero hxQ)
  have hxP : p (assemble x)≠0 := by
    intro h
    simp [h] at hxQ
  have hxSep : (p (assemble x)).Separable := by
    rw [hPin,crossoverWeightedPencil_diagonal]
    have hSplit : (∏ i∈S, (X-Polynomial.C (r i))).Separable :=
      Polynomial.separable_prod_X_sub_C_iff'.2 fun _ _ _ _ h ↦ hr h
    rw [mul_comm]
    exact hSplit.mul_unit ((isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr hv)).map Polynomial.C)
  have hQ₀ : Q≠0 := by
    intro h
    exact hxQ (by rw [← hQ,h,map_zero])
  have hR₀ : R≠0 := by
    intro h
    exact ((crossoverPencilResultant_ne_zero_iff _ _ hxP hxDeg).2 hxSep) (by rw [← hR,h,map_zero])
  rw [matrixLaw,(measurableEmbedding_assemble W l).ae_map_iff]
  filter_upwards [ae_eval_ne_zero_pi (entryLaw W) Q hQ₀,ae_eval_ne_zero_pi (entryLaw W) R hR₀] with y hyQ hyR
  have hyQ' : (p (assemble y)).coeff S.card≠0 := by rwa [← hQ]
  have hyP : p (assemble y)≠0 := by
    intro h
    simp [h] at hyQ'
  have hyDeg : (p (assemble y)).natDegree=S.card :=
    le_antisymm (natDegree_crossoverWeightedPencilPolynomial_le _ _ _) (Polynomial.le_natDegree_of_ne_zero hyQ')
  exact ⟨hyDeg,(crossoverPencilResultant_ne_zero_iff _ _ hyP hyDeg).1 (by rwa [← hR])⟩

end NHBandPoisson
