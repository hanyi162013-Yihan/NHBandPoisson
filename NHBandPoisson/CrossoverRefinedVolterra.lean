module

public import NHBandPoisson.GinibreResetVolterra
public import NHBandPoisson.GinibreComplexFrobenius
public import Mathlib.Tactic

/-! Refine any transfer partition by deterministic cuts of length at
most (m). This bounds the row energy of the reset Volterra part while
the incoming part still factors through the refined interval labels. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

theorem ginibreComplexFrobeniusSq_sparse_mul_le_of_row_energy {I : Type*} [Fintype I]
    (A V : Matrix I I ℂ) (s : ℕ)
    (hS : ∀ i, ((Finset.univ : Finset I).filter (fun j ↦ A i j ≠ 0)).card ≤ s)
    {B : ℝ} (hV : ∀ i, ∑ j, ‖V i j‖^2 ≤ B) :
    ginibreComplexFrobeniusSq (A*V) ≤ (s:ℝ)*B*ginibreComplexFrobeniusSq A := by
  classical
  let K (i : I) := Finset.univ.filter (fun j ↦ A i j ≠ 0)
  have hp (i j : I) : ‖(A*V) i j‖^2 ≤ (s:ℝ)*∑ a, ‖A i a‖^2*‖V a j‖^2 := by
    have hEq : (A*V) i j = ∑ a ∈ K i, A i a*V a j := by
      rw [Matrix.mul_apply,show K i=Finset.univ.filter (fun a ↦ A i a ≠ 0) from rfl,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : A i a=0 <;> simp [h]
    rw [hEq]
    calc
      _ ≤ (∑ a ∈ K i, ‖A i a*V a j‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ ((K i).card:ℝ)*(∑ a ∈ K i, ‖A i a‖^2*‖V a j‖^2) := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (K i) (fun _ ↦ (1:ℝ)) (fun a ↦ ‖A i a*V a j‖)
        simpa only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,norm_mul,mul_pow] using h
      _ ≤ _ := mul_le_mul (by exact_mod_cast hS i)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ by positivity))
        (Finset.sum_nonneg (fun _ _ ↦ by positivity)) (Nat.cast_nonneg _)
  have hRows (M : Matrix I I ℂ) : ginibreComplexFrobeniusSq M = ∑ i, ∑ j, ‖M i j‖^2 :=
    Finset.sum_comm
  rw [hRows,hRows]
  calc
    _ ≤ ∑ i, ∑ j, (s:ℝ)*∑ a, ‖A i a‖^2*‖V a j‖^2 :=
      Finset.sum_le_sum (fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hp i j)
    _ = (s:ℝ)*∑ i, ∑ a, ‖A i a‖^2*(∑ j, ‖V a j‖^2) := by
      simp only [← Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ (s:ℝ)*∑ i, ∑ a, ‖A i a‖^2*B := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      exact Finset.sum_le_sum (fun i _ ↦ Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left (hV a) (sq_nonneg _))
    _ = _ := by simp only [← Finset.sum_mul]; ring

section

variable {L : ℕ} {F C : Type*} [Fintype F] [DecidableEq F] [Fintype C] [DecidableEq C]
local notation "J" => Fin L
local notation "M" => Matrix F F ℂ
local notation "I" => J×F

/-- The second label records the deterministic cut. The start is the
later of the deterministic cut and the original interval start. -/
theorem exists_ginibreResetVolterra_refinement (H : J → M) (label : J → C) (start : C → ℕ)
    (hStart : ∀ i, start (label i) ≤ i.val) {m b : ℕ} (hm : 0 < m) (hL : L ≤ b*m)
    {B A : ℝ} (hB : 0 ≤ B) (hAB : B ≤ A)
    (hOld : ∀ i j, ‖ginibreResetVolterraMatrix H label start i j‖ ≤ B)
    (hOff : ∀ i j, ‖(ginibreCutVolterraMatrix H-ginibreResetVolterraMatrix H label start) i j‖ ≤ A) :
    ∃ V : Matrix I I ℂ, (∀ i j, ‖V i j‖ ≤ B) ∧
      (∀ i, ∑ j, ‖V i j‖^2 ≤ (m:ℝ)*(Fintype.card F:ℝ)*B^2) ∧
      (∀ i j, ‖(ginibreCutVolterraMatrix H-V) i j‖ ≤ A) ∧
      ∀ D : Matrix I I ℂ,
        let E := D*(ginibreCutVolterraMatrix H-V)
        (Matrix.fromBlocks (0 : Matrix I I ℂ) E (-Eᴴ) (0 : Matrix I I ℂ)).rank ≤
        2*(Fintype.card C*b*Fintype.card F) := by
  let p (i : J) : Fin b := ⟨i.val/m,(Nat.div_lt_iff_lt_mul hm).mpr (i.isLt.trans_le hL)⟩
  let label' (i : J) := (label i,p i)
  let start' (c : C×Fin b) := max (start c.1) (c.2.val*m)
  let V := ginibreResetVolterraMatrix H label' start'
  let V₀ := ginibreResetVolterraMatrix H label start
  let T := ginibreCutVolterraMatrix H
  have hStart' (i : J) : start' (label' i) ≤ i.val :=
    max_le (hStart i) (Nat.div_mul_le_self _ _)
  have hv (i j : I) : V i j = if (p i.1).val*m ≤ j.1.val then V₀ i j else 0 := by
    by_cases h : (p i.1).val*m ≤ j.1.val <;>
      simp [V,V₀,ginibreResetVolterraMatrix,start',label',h]
  have hOld' (i j : I) : ‖V i j‖ ≤ B := by
    rw [hv]
    split
    · exact hOld i j
    · simpa using hB
  refine ⟨V,hOld',?_,?_,?_⟩
  · intro i
    let s := (p i.1).val*m
    let t : Finset I := Finset.univ.filter fun j ↦ s ≤ j.1.val ∧ j.1.val < s+m
    have hi : i.1.val < s+m := by
      have h := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self (i.1.val/m))
      simpa only [p,s,Nat.succ_mul] using h
    have hz (j : I) (hj : j∉t) : V i j=0 := by
      change j∉Finset.univ.filter (fun j : I ↦ s ≤ j.1.val ∧ j.1.val < s+m) at hj
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hj
      unfold V ginibreResetVolterraMatrix
      rw [ite_eq_right]
      rintro ⟨h₁,h₂⟩
      exact hj ⟨(le_max_right _ _).trans h₁,(show j.1.val < i.1.val from h₂).trans hi⟩
    have hcard : t.card ≤ m*Fintype.card F := by
      let t' := (Finset.Ico s (s+m)).product (Finset.univ : Finset F)
      calc
        _ ≤ t'.card := Finset.card_le_card_of_injOn (fun j : I ↦ (j.1.val,j.2))
          (by intro j hj; simpa [t,t',and_assoc] using hj)
          (by intro j hj v hv h; change (j.1.val,j.2)=(v.1.val,v.2) at h
              exact Prod.ext (Fin.ext (congrArg (fun z : ℕ×F ↦ z.1) h)) (congrArg (fun z : ℕ×F ↦ z.2) h))
        _ = _ := by simp [t',Nat.card_Ico]
    calc
      _ = ∑ j ∈ t, ‖V i j‖^2 := by
        symm
        apply Finset.sum_subset (Finset.subset_univ t)
        intro j _ hj
        simp [hz j hj]
      _ ≤ ∑ _j ∈ t, B^2 := Finset.sum_le_sum (fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hOld' i j) 2)
      _ = (t.card:ℝ)*B^2 := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        rw [← Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
  · intro i j
    rw [Matrix.sub_apply,hv]
    split_ifs with h
    · exact hOff i j
    · rw [sub_zero]
      by_cases h' : start (label i.1) ≤ j.1.val ∧ j.1 < i.1
      · have hh : T i j=V₀ i j := by simp [T,V₀,ginibreCutVolterraMatrix,ginibreResetVolterraMatrix,h']
        change ‖T i j‖ ≤ A
        rw [hh]
        exact (hOld i j).trans hAB
      · have hh : V₀ i j=0 := by simp [V₀,ginibreResetVolterraMatrix,h']
        change ‖T i j‖ ≤ A
        have hh' := hOff i j
        change ‖T i j-V₀ i j‖ ≤ A at hh'
        rwa [hh,sub_zero] at hh'
  · intro D
    have h := rank_ginibreResidualVolterra_sub_reset_le H label' start' hStart' D
    simpa only [V,Fintype.card_prod,Fintype.card_fin] using h

/-- A fixed number of deterministic cuts makes the reset row energy
an arbitrarily small proportion of the full length as (L) grows. -/
theorem exists_ginibreResetVolterra_refinement_fraction
    (H : J → M) (label : J → C) (start : C → ℕ)
    (hStart : ∀ i, start (label i) ≤ i.val) {b : ℕ} (hb : 0 < b) (hbL : b ≤ L)
    {B A : ℝ} (hB : 0 ≤ B) (hAB : B ≤ A)
    (hOld : ∀ i j, ‖ginibreResetVolterraMatrix H label start i j‖ ≤ B)
    (hOff : ∀ i j, ‖(ginibreCutVolterraMatrix H-ginibreResetVolterraMatrix H label start) i j‖ ≤ A) :
    ∃ V : Matrix I I ℂ, (∀ i j, ‖V i j‖ ≤ B) ∧
      (∀ i, ∑ j, ‖V i j‖^2 ≤ (2/b)*(L:ℝ)*(Fintype.card F:ℝ)*B^2) ∧
      (∀ i j, ‖(ginibreCutVolterraMatrix H-V) i j‖ ≤ A) ∧
      ∀ D : Matrix I I ℂ,
        let E := D*(ginibreCutVolterraMatrix H-V)
        (Matrix.fromBlocks (0 : Matrix I I ℂ) E (-Eᴴ) (0 : Matrix I I ℂ)).rank ≤
          2*(Fintype.card C*b*Fintype.card F) := by
  let m := L/b+1
  have hm : 0 < m := Nat.succ_pos _
  have hCover : L ≤ b*m := by
    have h := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self (L/b))
    simpa only [m,Nat.mul_comm b (L/b+1)] using h.le
  obtain ⟨V,hV,hRow,hOff',hRank⟩ :=
    exists_ginibreResetVolterra_refinement H label start hStart hm hCover hB hAB hOld hOff
  refine ⟨V,hV,?_,hOff',hRank⟩
  intro i
  apply (hRow i).trans
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hbL' : (b:ℝ) ≤ L := by exact_mod_cast hbL
  have hm' : (m:ℝ) ≤ (2/b)*(L:ℝ) := by
    have hNat : (L/b)*b ≤ L := Nat.div_mul_le_self _ _
    have hReal : ((L/b:ℕ):ℝ)*(b:ℝ) ≤ L := by exact_mod_cast hNat
    simp only [m,Nat.cast_add,Nat.cast_one]
    rw [div_mul_eq_mul_div,le_div_iff₀ hb']
    nlinarith only [hReal,hbL']
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg _)) (sq_nonneg _)

theorem exists_ginibreVolterra_split_small_energy
    (H : J → M) (label : J → C) (start : C → ℕ)
    (hStart : ∀ i, start (label i) ≤ i.val) {b : ℕ} (hb : 0 < b) (hbL : b ≤ L)
    {B A : ℝ} (hB : 0 ≤ B) (hAB : B ≤ A)
    (hOld : ∀ i j, ‖ginibreResetVolterraMatrix H label start i j‖ ≤ B)
    (hOff : ∀ i j, ‖(ginibreCutVolterraMatrix H-ginibreResetVolterraMatrix H label start) i j‖ ≤ A)
    (D : Matrix I I ℂ) (s : ℕ)
    (hS : ∀ i, ((Finset.univ : Finset I).filter (fun j ↦ D i j ≠ 0)).card ≤ s) :
    ∃ E₀ E₁ : Matrix I I ℂ, E₀+E₁=D*ginibreCutVolterraMatrix H ∧
      ginibreComplexFrobeniusSq E₀ ≤
        (s:ℝ)*((2/b)*(L:ℝ)*(Fintype.card F:ℝ)*B^2)*ginibreComplexFrobeniusSq D ∧
      ginibreComplexFrobeniusSq E₁ ≤
        (s:ℝ)*((L:ℝ)*(Fintype.card F:ℝ)*A^2)*ginibreComplexFrobeniusSq D ∧
      (Matrix.fromBlocks (0 : Matrix I I ℂ) E₁ (-E₁ᴴ) (0 : Matrix I I ℂ)).rank ≤
        2*(Fintype.card C*b*Fintype.card F) := by
  obtain ⟨V,_,hV,hOff',hRank⟩ :=
    exists_ginibreResetVolterra_refinement_fraction H label start hStart hb hbL hB hAB hOld hOff
  let U := ginibreCutVolterraMatrix H-V
  refine ⟨D*V,D*U,?_,ginibreComplexFrobeniusSq_sparse_mul_le_of_row_energy D V s hS hV,?_,hRank D⟩
  · rw [← Matrix.mul_add,show V+U=ginibreCutVolterraMatrix H by dsimp only [U]; abel]
  · apply ginibreComplexFrobeniusSq_sparse_mul_le_of_row_energy D U s hS
    intro i
    calc
      _ ≤ ∑ _j : I, A^2 := Finset.sum_le_sum (fun j _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (hOff' i j) 2)
      _ = _ := by simp [Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul]

end

end NHBandPoisson
