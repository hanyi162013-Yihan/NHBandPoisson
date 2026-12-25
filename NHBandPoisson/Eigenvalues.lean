module

public import NHBandPoisson.SimpleSpectrum
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Topology.Instances.Matrix

/-! A Borel enumeration of all eigenvalues with algebraic multiplicity. -/

@[expose] public section

open MeasureTheory Polynomial
open scoped BigOperators

namespace NHBandPoisson

/-- Lexicographic order used only for eigenvalue enumeration. -/
@[instance_reducible] noncomputable def complexLexOrder : LinearOrder ℂ :=
  LinearOrder.lift' (fun z : ℂ ↦ toLex (z.re, z.im))
    (toLex.injective.comp Complex.equivRealProd.injective)

attribute [local instance] complexLexOrder

private theorem measurableSet_monotone (n : ℕ) :
    MeasurableSet {z : Fin n → ℂ | Monotone z} := by
  have h (i j : Fin n) : MeasurableSet {z : Fin n → ℂ | z i ≤ z j} := by
    have hi := Complex.continuous_re.comp (continuous_apply (A := fun _ : Fin n ↦ ℂ) i)
    have hj := Complex.continuous_re.comp (continuous_apply (A := fun _ : Fin n ↦ ℂ) j)
    have hi' := Complex.continuous_im.comp (continuous_apply (A := fun _ : Fin n ↦ ℂ) i)
    have hj' := Complex.continuous_im.comp (continuous_apply (A := fun _ : Fin n ↦ ℂ) j)
    convert (measurableSet_lt hi.measurable hj.measurable).union
      ((measurableSet_eq_fun hi.measurable hj.measurable).inter
        (measurableSet_le hi'.measurable hj'.measurable)) using 1
    ext z
    exact Prod.Lex.toLex_le_toLex
  have heq : {z : Fin n → ℂ | Monotone z} =
      ⋂ (i : Fin n) (j : Fin n) (_ : i ≤ j), {z : Fin n → ℂ | z i ≤ z j} := by
    ext z
    simp [Monotone]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    MeasurableSet.iInter fun _ : i ≤ j ↦ h i j

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem charpoly_roots_card (A : Matrix ι ι ℂ) :
    A.charpoly.roots.card = Fintype.card ι :=
  (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots.symm.trans
    A.charpoly_natDegree_eq_dim

noncomputable def rootList (A : Matrix ι ι ℂ) : List ℂ :=
  A.charpoly.roots.sort (fun x y : ℂ ↦ x ≤ y)

theorem rootList_length (A : Matrix ι ι ℂ) :
    (rootList A).length = Fintype.card ι :=
  (Multiset.length_sort (s := A.charpoly.roots) (· ≤ ·)).trans (charpoly_roots_card A)

/-- The eigenvalues listed in lexicographic order of real and imaginary parts. -/
noncomputable def orderedEigenvalues (A : Matrix ι ι ℂ) : Fin (Fintype.card ι) → ℂ :=
  fun i ↦ (rootList A).get (Fin.cast (rootList_length A).symm i)

private theorem ofFn_cast_get {l : List ℂ} {n : ℕ} (h : l.length = n) :
    List.ofFn (fun i : Fin n ↦ l.get (Fin.cast h.symm i)) = l := by
  subst n
  exact List.ofFn_get l

private theorem orderedEigenvalues_ofFn (A : Matrix ι ι ℂ) :
    List.ofFn (orderedEigenvalues A) = rootList A :=
  ofFn_cast_get (rootList_length A)

theorem orderedEigenvalues_eq_of_charpoly_eq {A B : Matrix ι ι ℂ}
    (h : A.charpoly = B.charpoly) : orderedEigenvalues A = orderedEigenvalues B := by
  apply List.ofFn_injective
  rw [orderedEigenvalues_ofFn, orderedEigenvalues_ofFn, rootList, rootList, h]

/-- The tuple represents the exact root multiset, including repeated roots. -/
theorem orderedEigenvalues_multiset (A : Matrix ι ι ℂ) :
    (↑(List.ofFn (orderedEigenvalues A)) : Multiset ℂ) = A.charpoly.roots := by
  rw [orderedEigenvalues_ofFn, rootList, Multiset.sort_eq]

theorem orderedEigenvalues_injective_of_separable {A : Matrix ι ι ℂ}
    (hA : A.charpoly.Separable) : Function.Injective (orderedEigenvalues A) := by
  apply List.nodup_ofFn.1
  change ((↑(List.ofFn (orderedEigenvalues A)) : Multiset ℂ)).Nodup
  rw [orderedEigenvalues_multiset]
  exact Polynomial.nodup_roots hA

theorem mem_roots_iff_exists_orderedEigenvalues (A : Matrix ι ι ℂ) (z : ℂ) :
    z ∈ A.charpoly.roots ↔ ∃ j, orderedEigenvalues A j = z := by
  rw [← orderedEigenvalues_multiset]
  exact List.mem_ofFn

theorem orderedEigenvalues_isRoot (A : Matrix ι ι ℂ) (j : Fin (Fintype.card ι)) :
    A.charpoly.IsRoot (orderedEigenvalues A j) :=
  Polynomial.isRoot_of_mem_roots ((mem_roots_iff_exists_orderedEigenvalues _ _).2 ⟨j, rfl⟩)

theorem separable_iff_orderedEigenvalues_injective (A : Matrix ι ι ℂ) :
    A.charpoly.Separable ↔ Function.Injective (orderedEigenvalues A) := by
  rw [← Polynomial.nodup_roots_iff_of_splits A.charpoly_monic.ne_zero
    (IsAlgClosed.splits _), ← orderedEigenvalues_multiset]
  exact List.nodup_ofFn

private theorem orderedEigenvalues_monotone (A : Matrix ι ι ℂ) :
    Monotone (orderedEigenvalues A) := by
  rw [← List.sortedLE_ofFn_iff, orderedEigenvalues_ofFn]
  exact (Multiset.pairwise_sort (A.charpoly.roots) (fun x y : ℂ ↦ x ≤ y)).sortedLE

private noncomputable def tuplePolynomial {n : ℕ} (z : Fin n → ℂ) : ℂ[X] :=
  ∏ i, (X - C (z i))

private theorem tuplePolynomial_eq_multiset {n : ℕ} (z : Fin n → ℂ) :
    tuplePolynomial z =
      (((↑(List.ofFn z)) : Multiset ℂ).map fun w ↦ X - C w).prod := by
  change (∏ i, (X - C (z i))) = ((List.ofFn z).map fun w ↦ X - C w).prod
  rw [List.map_ofFn, List.prod_ofFn]
  rfl

private theorem tuplePolynomial_orderedEigenvalues (A : Matrix ι ι ℂ) :
    tuplePolynomial (orderedEigenvalues A) = A.charpoly := by
  rw [tuplePolynomial_eq_multiset, orderedEigenvalues_multiset]
  exact ((IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic).symm

private theorem continuous_tuplePolynomial_coeff (n k : ℕ) :
    Continuous (fun z : Fin n → ℂ ↦ (tuplePolynomial z).coeff k) := by
  let p : (MvPolynomial (Fin n) ℂ)[X] := ∏ i, (X - C (MvPolynomial.X i))
  have heval (z : Fin n → ℂ) : p.map (MvPolynomial.eval z) = tuplePolynomial z := by
    change (Polynomial.mapRingHom (MvPolynomial.eval z)) _ = _
    simp [p, tuplePolynomial]
  convert (p.coeff k).continuous_eval using 1
  funext z
  rw [← Polynomial.coeff_map, heval]

theorem continuous_charpoly_coeff (k : ℕ) :
    Continuous (fun A : Matrix ι ι ℂ ↦ A.charpoly.coeff k) := by
  let S : Matrix ι ι (MvPolynomial (ι × ι) ℂ) := fun i j ↦ MvPolynomial.X (i, j)
  let flatten : Matrix ι ι ℂ → ι × ι → ℂ := fun A i ↦ A i.1 i.2
  have hf : Continuous flatten := by
    apply continuous_pi
    intro p
    exact (continuous_id (X := Matrix ι ι ℂ)).matrix_elem p.1 p.2
  have hs (A : Matrix ι ι ℂ) : S.map (MvPolynomial.eval (flatten A)) = A := by
    ext i j
    change (MvPolynomial.eval (flatten A)) (MvPolynomial.X (i, j)) = A i j
    exact MvPolynomial.eval_X (i, j)
  convert (S.charpoly.coeff k).continuous_eval.comp hf using 1
  funext A
  rw [Function.comp_apply, ← Polynomial.coeff_map, ← S.charpoly_map, hs]

private theorem tupleCoeffs_injOn (n : ℕ) :
    Set.InjOn (fun z : Fin n → ℂ ↦ fun k : ℕ ↦ (tuplePolynomial z).coeff k)
      {z | Monotone z} := by
  intro x hx y hy heq
  have hpoly : tuplePolynomial x = tuplePolynomial y :=
    Polynomial.ext fun k ↦ congrFun heq k
  have hm := congrArg Polynomial.roots hpoly
  rw [tuplePolynomial_eq_multiset, tuplePolynomial_eq_multiset,
    Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at hm
  exact List.ofFn_injective
    (List.Perm.eq_of_sortedLE hx.sortedLE_ofFn hy.sortedLE_ofFn (Multiset.coe_eq_coe.mp hm))

/-- The lexicographic enumeration is Borel. The coefficient map is continuous
and injective when restricted to sorted tuples. -/
theorem measurable_orderedEigenvalues :
    Measurable (orderedEigenvalues (ι := ι)) := by
  let coeffs : (Fin (Fintype.card ι) → ℂ) → ℕ → ℂ := fun z k ↦ (tuplePolynomial z).coeff k
  let sorted : Set (Fin (Fintype.card ι) → ℂ) := {z | Monotone z}
  let toSorted (A : Matrix ι ι ℂ) : sorted :=
    ⟨orderedEigenvalues A, orderedEigenvalues_monotone A⟩
  have he : MeasurableEmbedding (sorted.domRestrict coeffs) :=
    (continuous_pi (continuous_tuplePolynomial_coeff (Fintype.card ι))).continuousOn
      |>.measurableEmbedding (measurableSet_monotone _) (tupleCoeffs_injOn _)
  have hm : Measurable (sorted.domRestrict coeffs ∘ toSorted) := by
    have hcomp : sorted.domRestrict coeffs ∘ toSorted =
        fun A : Matrix ι ι ℂ ↦ fun k : ℕ ↦ A.charpoly.coeff k := by
      funext A k
      exact congrArg (fun p : ℂ[X] ↦ p.coeff k) (tuplePolynomial_orderedEigenvalues A)
    rw [hcomp]
    exact (continuous_pi fun k ↦ continuous_charpoly_coeff (ι := ι) k).measurable
  exact measurable_subtype_coe.comp (he.measurable_comp_iff.mp hm)

theorem measurableSet_charpoly_separable :
    MeasurableSet {A : Matrix ι ι ℂ | A.charpoly.Separable} := by
  have hs : {A : Matrix ι ι ℂ | A.charpoly.Separable} =
      ⋂ (i : Fin (Fintype.card ι)) (j : Fin (Fintype.card ι)) (_ : i ≠ j),
        {A | orderedEigenvalues A i ≠ orderedEigenvalues A j} := by
    ext A
    simp [separable_iff_orderedEigenvalues_injective, Function.Injective, not_imp_not]
  rw [hs]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    MeasurableSet.iInter fun _ : i ≠ j ↦
      (measurableSet_eq_fun (measurable_orderedEigenvalues.eval (a := i))
        (measurable_orderedEigenvalues.eval (a := j))).compl

end NHBandPoisson
