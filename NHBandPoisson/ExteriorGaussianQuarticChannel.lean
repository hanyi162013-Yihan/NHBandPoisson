module

public import NHBandPoisson.ExteriorGaussianSigns
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Both Gaussian contractions produce the same ordered quartic interaction up to its sign. -/

@[expose] public section

open ExteriorAlgebra
open scoped BigOperators

namespace NHBandPoisson

variable {R V I J K L : Type*} [CommRing R] [AddCommGroup V] [Module R V]
variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]

private theorem sum_four_rotate {A : Type*} [AddCommMonoid A] (f : I → J → K → L → A) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  let g (p : (K × L) × (I × J)) := f p.2.1 p.2.2 p.1.1 p.1.2
  simpa only [g,Fintype.sum_prod_type,Equiv.prodComm_apply,Prod.swap] using
    (Equiv.prodComm (I × J) (K × L)).sum_comp g

theorem exteriorGaussian_quarticChannel_eq
    (a : K → I → V) (b : J → K → V) (c : L → J → V) (d : I → L → V) :
    (∑ i, ∑ j, (∑ k, ι R (a k i) * ι R (b j k)) *
      (∑ l, ι R (c l j) * ι R (d i l))) =
      -(∑ k, ∑ l, (∑ i, ι R (a k i) * ι R (d i l)) *
        (∑ j, ι R (c l j) * ι R (b j k))) := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  have h (i : I) (j : J) (k : K) (l : L) :
      (ι R (a k i) * ι R (b j k)) * (ι R (c l j) * ι R (d i l)) =
        -((ι R (a k i) * ι R (d i l)) * (ι R (c l j) * ι R (b j k))) :=
    exteriorGenerator_quartic_exchange _ _ _ _
  simp_rw [h]
  simp_rw [Finset.sum_neg_distrib]
  congr 1
  let f (i : I) (j : J) (k : K) (l : L) :=
    (ι R (a k i) * ι R (d i l)) * (ι R (c l j) * ι R (b j k))
  change (∑ i, ∑ j, ∑ l, ∑ k, f i j k l) = ∑ k, ∑ l, ∑ j, ∑ i, f i j k l
  calc
    _ = ∑ i, ∑ j, ∑ k, ∑ l, f i j k l := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
    _ = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := sum_four_rotate f
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_comm]

end NHBandPoisson
