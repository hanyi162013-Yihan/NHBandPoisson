module

public import NHBandPoisson.GinibreOrbitalCauchyDeterminant
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The absolute off-diagonal products needed for the corner Jacobian. -/

@[expose] public noncomputable section

open Matrix Finset

namespace NHBandPoisson

variable {n : ℕ}

theorem ginibreVandermonde_det_pos (z : Fin n → ℝ) (hz : StrictMono z) :
    0 < (Matrix.vandermonde z).det := by
  rw [Matrix.det_vandermonde]
  exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦
    sub_pos.mpr (hz (Finset.mem_Ioi.mp hj))

theorem ginibreProd_abs_erase_eq_vandermonde_sq (z : Fin n → ℝ) (hz : StrictMono z) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, |z i-z j|) = (Matrix.vandermonde z).det^2 := by
  classical
  let f (i j : Fin n) : ℝ := if i<j then z j-z i else 1
  have h (i : Fin n) : (∏ j ∈ Finset.univ.erase i, |z i-z j|) = ∏ j, f i j * f j i := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    simp only [f,lt_irrefl,ite_false,mul_one]
    apply Finset.prod_congr rfl
    intro j hj
    have hij : i≠j := Ne.symm (Finset.mem_erase.mp hj).1
    rcases lt_or_gt_of_ne hij with hj|hj
    · simp [hj,not_lt_of_gt hj,abs_sub_comm (z i) (z j),abs_of_pos (sub_pos.mpr (hz hj))]
    · simp [hj,not_lt_of_gt hj,abs_of_pos (sub_pos.mpr (hz hj))]
  have hF : (∏ i, ∏ j, f i j)=(Matrix.vandermonde z).det := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_filter]
    congr 1
    ext j
    simp
  simp_rw [h,Finset.prod_mul_distrib]
  rw [Finset.prod_comm (f:=fun i j ↦ f j i),hF,pow_two]

theorem ginibreVandermonde_det_castSucc (a : Fin (n+1) → ℝ) :
    (Matrix.vandermonde a).det =
      (Matrix.vandermonde (fun i : Fin n ↦ a i.castSucc)).det *
        ∏ i : Fin n, (a (Fin.last n)-a i.castSucc) := by
  classical
  rw [Matrix.det_vandermonde,Matrix.det_vandermonde,Fin.prod_univ_castSucc]
  have hLast : Finset.Ioi (Fin.last n)=∅ := by
    ext i
    simp [not_lt_of_ge (Fin.le_last i)]
  rw [hLast,Finset.prod_empty,mul_one,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hS : Finset.Ioi i.castSucc =
      insert (Fin.last n) ((Finset.Ioi i).map Fin.castSuccEmb) := by
    rw [Fin.map_castSuccEmb_Ioi]
    ext j
    simp only [Finset.mem_Ioi,Finset.mem_insert,Finset.mem_Ioo]
    have hlt : i.castSucc < Fin.last n := i.isLt
    constructor
    · intro h
      rcases eq_or_lt_of_le (Fin.le_last j) with rfl|hj
      · exact Or.inl rfl
      · exact Or.inr ⟨h,hj⟩
    · rintro (rfl|⟨h,_⟩)
      · exact hlt
      · exact h
  rw [hS,Finset.prod_insert,Finset.prod_map,mul_comm]
  · rfl
  · rw [Fin.map_castSuccEmb_Ioi]
    simp

theorem ginibreProd_abs_erase_castSucc (a : Fin (n+1) → ℝ) (ha : StrictMono a) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i.castSucc, |a i.castSucc-a j|) =
      (Matrix.vandermonde a).det*(Matrix.vandermonde (fun i : Fin n ↦ a i.castSucc)).det := by
  classical
  let c := ∏ i : Fin n, (a (Fin.last n)-a i.castSucc)
  have hLast : (∏ j ∈ Finset.univ.erase (Fin.last n), |a (Fin.last n)-a j|) = c := by
    unfold c
    symm
    apply Finset.prod_bij (fun i _ ↦ i.castSucc)
    · intro i _
      exact Finset.mem_erase.mpr ⟨ne_of_lt i.isLt,Finset.mem_univ _⟩
    · intro i _ j _ h
      exact Fin.castSucc_injective _ h
    · intro j hj
      obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hj).1
      exact ⟨i,Finset.mem_univ _,by simpa using hi⟩
    · intro i _
      exact (abs_of_pos (sub_pos.mpr (ha i.isLt))).symm
  have hPos : 0<c := Finset.prod_pos fun i _ ↦ sub_pos.mpr (ha i.isLt)
  have h := ginibreProd_abs_erase_eq_vandermonde_sq a ha
  rw [Fin.prod_univ_castSucc,hLast] at h
  have hV : (Matrix.vandermonde a).det =
      (Matrix.vandermonde (fun i : Fin n ↦ a i.castSucc)).det*c :=
    ginibreVandermonde_det_castSucc a
  apply mul_right_cancel₀ hPos.ne'
  rw [h,pow_two]
  conv_rhs => rw [mul_assoc,← hV]

end NHBandPoisson
