module

public import NHBandPoisson.CrossoverCompactHeatCorrection

/-! The compact heat correction is expressed by the traceless
Hilbert–Schmidt square and the Weyl energy at each rank. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

private theorem sum_pair_sub_sq (k : ℕ) (θ : Fin k → ℝ) :
    (∑ i, ∑ j, if i<j then (θ i-θ j)^2 else 0)=
      (k:ℝ)*(∑ i, (θ i)^2)-(∑ i, θ i)^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let v := θ (Fin.last k)
    let f (i : Fin k) := θ i.castSucc
    have hRow (i : Fin k) :
        (∑ j : Fin (k+1), if i.castSucc<j then (f i-θ j)^2 else 0)=
          (∑ j : Fin k, if i<j then (f i-f j)^2 else 0)+(f i-v)^2 := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.castSucc_lt_castSucc_iff,Fin.castSucc_lt_last,ite_eq_left,f,v]
    have hLast : (∑ j : Fin (k+1), if Fin.last k<j then (v-θ j)^2 else 0)=0 := by
      apply Finset.sum_eq_zero
      exact fun j _ ↦ ite_eq_right (not_lt_of_ge (Fin.le_last j))
    have hCross : (∑ i, (f i-v)^2)=
        (∑ i, (f i)^2) - 2*v*(∑ i, f i)+(k:ℝ)*v^2 := by
      simp_rw [show ∀ u : ℝ, (u-v)^2=u^2-2*v*u+v^2 by intro u; ring,
        Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
      simp
    rw [Fin.sum_univ_castSucc,hLast,add_zero]
    change (∑ i : Fin k, ∑ j : Fin (k+1), if i.castSucc<j then (f i-θ j)^2 else 0)=_
    simp_rw [hRow]
    rw [Finset.sum_add_distrib,ih f,hCross]
    rw [Fin.sum_univ_castSucc (f := fun i ↦ (θ i)^2),Fin.sum_univ_castSucc (f := θ),
      Nat.cast_succ]
    dsimp only [f,v]
    ring

theorem crossoverCompactRootQuadratic_eq_trace (k : ℕ) (θ : Fin k → ℝ) :
    crossoverCompactRootQuadratic θ=((k:ℝ)*(∑ i, (θ i)^2)-(∑ i, θ i)^2)/24 := by
  have h (p : FlagLowerEntry k) : ((θ p.1-θ p.2.val)/2)^2/6=(θ p.1-θ p.2.val)^2/24 := by ring
  unfold crossoverCompactRootQuadratic
  simp_rw [h,← Finset.sum_div,Fintype.sum_sigma]
  rw [← sum_pair_sub_sq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter fun j : Fin k ↦ i<j)
    (p := fun j ↦ i<j) (fun j ↦ by simp) (fun j ↦ (θ i-θ j)^2)).symm

private theorem sum_fin_cast (k : ℕ) : (∑ i : Fin k, (i.val:ℝ))=(k:ℝ)*(k-1)/2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,Nat.cast_succ]
    ring

private theorem sum_fin_cast_sq (k : ℕ) :
    (∑ i : Fin k, (i.val:ℝ)^2)=(k:ℝ)*(k-1)*(2*(k:ℝ)-1)/6 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,Nat.cast_succ]
    ring

theorem ginibreWeylZeroEnergy_eq_rank (k : ℕ) :
    ginibreWeylZeroEnergy k=(k:ℝ)*((k:ℝ)^2-1)/12 := by
  let c := ginibreWeylFrequencyCenter k
  have h (x : ℝ) : (x-c)^2=x^2-2*c*x+c^2 := by ring
  unfold ginibreWeylZeroEnergy
  change (∑ i : Fin k, ((i.val:ℝ)-c)^2)=_
  simp_rw [h,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    sum_fin_cast,sum_fin_cast_sq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold c ginibreWeylFrequencyCenter
  ring

theorem crossoverCompactRootQuadratic_eq_hermitian (k : ℕ)
    (X : Matrix (Fin k) (Fin k) ℂ) (hX : X.IsHermitian) :
    crossoverCompactRootQuadratic hX.eigenvalues =
      ((k:ℝ)*ginibreHilbertSchmidtSq X-(X.trace.re)^2)/24 := by
  rw [crossoverCompactRootQuadratic_eq_trace,ginibreHilbertSchmidtSq_hermitian_eigenvalues X hX,
    hX.trace_eq_sum_eigenvalues,Complex.re_sum]
  rfl

end NHBandPoisson
