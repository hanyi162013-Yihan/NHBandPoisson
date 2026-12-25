module

public import NHBandPoisson.GinibreDiagonalDeterminantExpansion
public import Mathlib.Analysis.Complex.Basic

/-! Arc-pencil coefficients are principal minors supported on the
active coordinates. In particular the degree is the size of the arc
projection when the complementary minor is nonsingular. -/

@[expose] public noncomputable section

open Matrix Polynomial
open scoped BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

section Ring

variable {K : Type*} [CommRing K]
local notation "N" => Matrix I I K

def crossoverWeightedPencilPolynomial (S : Finset I) (A : N) (v : I→K) : K[X] :=
  (A.map Polynomial.C+Matrix.diagonal (fun i ↦ if i∈S then Polynomial.C (v i)*X else 0)).det

theorem eval_crossoverWeightedPencilPolynomial (S : Finset I) (A : N) (v : I→K) (u : K) :
    (crossoverWeightedPencilPolynomial S A v).eval u=
      (A+Matrix.diagonal (fun i ↦ if i∈S then v i*u else 0)).det := by
  change Polynomial.evalRingHom u (crossoverWeightedPencilPolynomial S A v)=_
  unfold crossoverWeightedPencilPolynomial
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i=j
  · subst j
    by_cases hi : i∈S <;> simp [hi]
  · simp [Matrix.diagonal_apply_ne _ hij]

theorem map_crossoverWeightedPencilPolynomial {K' : Type*} [CommRing K']
    (f : K→+*K') (S : Finset I) (A : N) (v : I→K) :
    (crossoverWeightedPencilPolynomial S A v).map f=
      crossoverWeightedPencilPolynomial S (A.map f) (fun i ↦ f (v i)) := by
  change Polynomial.mapRingHom f (crossoverWeightedPencilPolynomial S A v)=_
  unfold crossoverWeightedPencilPolynomial
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i=j
  · subst j
    by_cases hi : i∈S <;> simp [hi]
  · simp [Matrix.diagonal_apply_ne _ hij]

theorem crossoverWeightedPencilPolynomial_eq_sum_principal (S : Finset I) (A : N) (v : I→K) :
    crossoverWeightedPencilPolynomial S A v=
      ∑ s∈S.powerset,
        Polynomial.C ((∏ i∈s, v i)*
          (A.submatrix (Subtype.val : (sᶜ : Finset I)→I) Subtype.val).det)*X^s.card := by
  classical
  let d (i : I) : K[X] := if i∈S then Polynomial.C (v i)*X else 0
  let minor (s : Finset I) : K[X] :=
    ((A.map Polynomial.C).submatrix (Subtype.val : s→I) Subtype.val).det
  let L (s : Finset I) : K[X] := (∏ i∈s, d i)*minor (sᶜ)
  let c : Equiv.Perm (Finset I) := ⟨compl,compl,compl_compl,compl_compl⟩
  unfold crossoverWeightedPencilPolynomial
  rw [det_add_diagonal_eq_sum_principal]
  calc
    _ = ∑ s : Finset I, L s := by
      apply Fintype.sum_equiv c
      intro s
      change (∏ i∈sᶜ, d i)*minor s=(∏ i∈sᶜ, d i)*minor sᶜᶜ
      rw [compl_compl]
    _ = _ := by
      rw [show S.powerset=Finset.univ.filter (fun s ↦ s⊆S) by ext s; simp,
        Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro s _
      by_cases hs : s⊆S
      · have hProd : (∏ i∈s, d i)= Polynomial.C (∏ i∈s, v i)*X^s.card := by
          calc
            _ = ∏ i∈s, (Polynomial.C (v i)*X) :=
              Finset.prod_congr rfl fun i hi ↦ ite_eq_left (hs hi)
            _ = _ := by rw [Finset.prod_mul_distrib,← map_prod,Finset.prod_const]
        have hDet : minor sᶜ=Polynomial.C ((A.submatrix
              (Subtype.val : (sᶜ : Finset I)→I) Subtype.val).det) := by
          exact (RingHom.map_det Polynomial.C _).symm
        rw [ite_eq_left hs]
        change (∏ i∈s, d i)*minor sᶜ=_
        rw [hProd,hDet,map_mul]
        ring
      · obtain ⟨i,hi,hNot⟩ := Finset.not_subset.mp hs
        have hProd : (∏ j∈s, d j)=0 := Finset.prod_eq_zero hi (ite_eq_right hNot)
        simp [hs,L,hProd]

theorem coeff_crossoverWeightedPencilPolynomial_card (S : Finset I) (A : N) (v : I→K) :
    (crossoverWeightedPencilPolynomial S A v).coeff S.card=
      (∏ i∈S, v i)*(A.submatrix (Subtype.val : (Sᶜ : Finset I)→I) Subtype.val).det := by
  classical
  rw [crossoverWeightedPencilPolynomial_eq_sum_principal,Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single S]
  · simp
  · intro s hs hne
    have hSub := Finset.mem_powerset.mp hs
    have hCard : s.card<S.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSub,hne⟩)
    simp [hCard.ne']
  · exact fun h ↦ (h (Finset.mem_powerset.mpr (Finset.Subset.refl _))).elim

theorem natDegree_crossoverWeightedPencilPolynomial_le (S : Finset I) (A : N) (v : I→K) :
    (crossoverWeightedPencilPolynomial S A v).natDegree≤S.card := by
  classical
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro m hm
  rw [crossoverWeightedPencilPolynomial_eq_sum_principal,Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro s hs
  have hCard := Finset.card_le_card (Finset.mem_powerset.mp hs)
  simp only [Polynomial.coeff_C_mul_X_pow,ite_eq_right (Nat.ne_of_gt (hCard.trans_lt hm))]

end Ring

theorem natDegree_crossoverWeightedPencilPolynomial (S : Finset I) (A : M) (v : I→ℂ)
    (hv : ∀ i∈S, v i≠0) (hA : (A.submatrix (Subtype.val : (Sᶜ : Finset I)→I) Subtype.val).det≠0) :
    (crossoverWeightedPencilPolynomial S A v).natDegree=S.card := by
  refine le_antisymm (natDegree_crossoverWeightedPencilPolynomial_le S A v) ?_
  apply Polynomial.le_natDegree_of_ne_zero
  rw [coeff_crossoverWeightedPencilPolynomial_card]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr hv) hA

def crossoverArcPencilPolynomial (S : Finset I) (A : M) (ε : ℂ) : ℂ[X] :=
  crossoverWeightedPencilPolynomial S A (fun _ ↦ -ε)

theorem eval_crossoverArcPencilPolynomial (S : Finset I) (A : M) (ε u : ℂ) :
    (crossoverArcPencilPolynomial S A ε).eval u=
      (A+Matrix.diagonal (fun i ↦ if i∈S then -ε*u else 0)).det :=
  eval_crossoverWeightedPencilPolynomial S A _ u

theorem coeff_crossoverArcPencilPolynomial_card (S : Finset I) (A : M) (ε : ℂ) :
    (crossoverArcPencilPolynomial S A ε).coeff S.card=
      (-ε)^S.card*(A.submatrix (Subtype.val : (Sᶜ : Finset I)→I) Subtype.val).det := by
  simpa only [crossoverArcPencilPolynomial,Finset.prod_const] using
    coeff_crossoverWeightedPencilPolynomial_card S A (fun _ ↦ -ε)

theorem natDegree_crossoverArcPencilPolynomial (S : Finset I) (A : M) {ε : ℂ}
    (hε : ε≠0) (hA : (A.submatrix (Subtype.val : (Sᶜ : Finset I)→I) Subtype.val).det≠0) :
    (crossoverArcPencilPolynomial S A ε).natDegree=S.card :=
  natDegree_crossoverWeightedPencilPolynomial S A _ (fun _ _ ↦ neg_ne_zero.mpr hε) hA

end NHBandPoisson
