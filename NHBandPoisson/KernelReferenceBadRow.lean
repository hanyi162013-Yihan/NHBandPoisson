module

public import NHBandPoisson.KernelMultinomialChernoff
public import NHBandPoisson.KernelBadRows
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Independent truncated reference rows and the joint bad-row bound. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

abbrev KernelReferenceRowState := Σ _ : ℕ, Fin 3 → ℕ

def kernelReferenceRowStates (W : ℕ) (terminal : Bool) : Finset KernelReferenceRowState :=
  (Finset.range W).sigma (fun l ↦ kernelNominalRows (W-(if terminal then 1 else 0)-l))

noncomputable def kernelReferenceRowWeight (W : ℕ) (terminal : Bool) (q : ℝ)
    (x : KernelReferenceRowState) : ℝ :=
  kernelPoissonWeight ((W : ℝ)*q) x.1 * kernelMultinomialWeight (W-(if terminal then 1 else 0)-x.1) x.2

def kernelReferenceRowBad (W : ℕ) (q ε : ℝ) (x : KernelReferenceRowState) : Prop :=
  (W : ℝ)*ε < |(x.1 : ℝ)-(W : ℝ)*q| ∨
    ∃ j : Fin 3, (W : ℝ)*ε < |(x.2 j : ℝ)-(W : ℝ)*(1-q)/3|

noncomputable instance (W : ℕ) (q ε : ℝ) (x : KernelReferenceRowState) :
    Decidable (kernelReferenceRowBad W q ε x) := by
  unfold kernelReferenceRowBad
  infer_instance

theorem truncatedPoisson_sum_le_one (N : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ∑ l ∈ Finset.range N, kernelPoissonWeight t l ≤ 1 := by
  simpa using truncatedPoisson_centered_expMoment_le N t 0 ht

theorem kernelReferenceRowWeight_nonneg (W : ℕ) (terminal : Bool) (q : ℝ) (hq : 0 ≤ q)
    (x : KernelReferenceRowState) : 0 ≤ kernelReferenceRowWeight W terminal q x := by
  unfold kernelReferenceRowWeight
  apply mul_nonneg _ (kernelMultinomialWeight_nonneg _ _)
  unfold kernelPoissonWeight
  positivity

theorem sum_kernelReferenceRowWeight_le_one (W : ℕ) (terminal : Bool) (q : ℝ) (hq : 0 ≤ q) :
    ∑ x ∈ kernelReferenceRowStates W terminal, kernelReferenceRowWeight W terminal q x ≤ 1 := by
  unfold kernelReferenceRowStates
  rw [Finset.sum_sigma]
  simp only [kernelReferenceRowWeight,← Finset.mul_sum,sum_kernelMultinomialWeight,mul_one]
  exact truncatedPoisson_sum_le_one W ((W : ℝ)*q) (by positivity)

private theorem sum_kernelCells_large (W A : ℕ) (hA : A ≤ W) (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 2) :
    ∑ C ∈ kernelNominalRows A, (if ∃ j : Fin 3, (W : ℝ)*ε < |(C j : ℝ)-(A : ℝ)/3|
      then kernelMultinomialWeight A C else 0) ≤ 6*Real.exp (-(W : ℝ)*ε^2/4) := by
  let E (C : Fin 3 → ℕ) (j : Fin 3) := (W : ℝ)*ε < |(C j : ℝ)-(A : ℝ)/3|
  let m := kernelMultinomialWeight A
  have h (C : Fin 3 → ℕ) : (if ∃ j, E C j then m C else 0) ≤ ∑ j, (if E C j then m C else 0) := by
    have hn (j : Fin 3) : 0 ≤ (if E C j then m C else 0) := by split <;> simp [m,kernelMultinomialWeight_nonneg]
    by_cases h : ∃ j, E C j
    · rw [ite_eq_left h]
      obtain ⟨j,hj⟩ := h
      simpa only [ite_eq_left hj] using Finset.single_le_sum (fun i _ ↦ hn i) (Finset.mem_univ j)
    · rw [ite_eq_right h]
      exact Finset.sum_nonneg fun i _ ↦ hn i
  calc
    _ ≤ ∑ C ∈ kernelNominalRows A, ∑ j, (if E C j then m C else 0) := Finset.sum_le_sum (fun C _ ↦ h C)
    _ = ∑ j, ∑ C ∈ kernelNominalRows A, (if E C j then m C else 0) := Finset.sum_comm
    _ ≤ ∑ _j : Fin 3, 2*Real.exp (-(W : ℝ)*ε^2/4) := Finset.sum_le_sum fun j _ ↦
      kernelMultinomial_scaled_absTail_le A W hA ε hε hε' j
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- An interior reference row is bad with at most eight times the
exponential bound. The center displacement is paid by the Poisson tail. -/
theorem sum_kernelReferenceRowBad_le (W : ℕ) (q ε : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hε : 0 ≤ ε) (hε' : ε ≤ 2) :
    ∑ x ∈ kernelReferenceRowStates W false, (if kernelReferenceRowBad W q ε x
      then kernelReferenceRowWeight W false q x else 0) ≤ 8*Real.exp (-(W : ℝ)*ε^2/16) := by
  let t := (W : ℝ)*q
  let P := kernelPoissonWeight t
  let em := Real.exp (-(W : ℝ)*ε^2/16)
  let badL (l : ℕ) : Prop := (W : ℝ)*ε < |(l : ℝ)-t|
  have hP (l : ℕ) : 0 ≤ P l := by unfold P kernelPoissonWeight t; positivity
  have hInner (l : ℕ) (hl : l ∈ Finset.range W) :
      ∑ C ∈ kernelNominalRows (W-l), (if kernelReferenceRowBad W q ε ⟨l,C⟩
        then kernelMultinomialWeight (W-l) C else 0) ≤ (if badL l then 1 else 0) + 6*em := by
    by_cases hb : badL l
    · have hAll (C : Fin 3 → ℕ) : kernelReferenceRowBad W q ε ⟨l,C⟩ := Or.inl hb
      simp only [hAll,ite_true,ite_eq_left hb,sum_kernelMultinomialWeight]
      exact le_add_of_nonneg_right (by unfold em; positivity)
    · rw [ite_eq_right hb,zero_add]
      have hclose : |(l : ℝ)-t| ≤ (W : ℝ)*ε := le_of_not_gt hb
      have hlW : l ≤ W := (Finset.mem_range.mp hl).le
      have hcent : |((W-l : ℕ) : ℝ)/3 - (W : ℝ)*(1-q)/3| ≤ (W : ℝ)*ε/3 := by
        rw [Nat.cast_sub hlW,show ((W : ℝ)-(l : ℝ))/3-(W : ℝ)*(1-q)/3 = (t-(l : ℝ))/3 by unfold t; ring,
          abs_div,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),abs_sub_comm t]
        exact div_le_div_of_nonneg_right hclose (by norm_num)
      have hIncl (C : Fin 3 → ℕ) (hc : kernelReferenceRowBad W q ε ⟨l,C⟩) :
          ∃ j : Fin 3, (W : ℝ)*(ε/2) < |(C j : ℝ)-((W-l : ℕ) : ℝ)/3| := by
        rcases hc with h | ⟨j,h⟩
        · exact (hb h).elim
        · refine ⟨j,?_⟩
          have htri := abs_sub_le (C j : ℝ) (((W-l : ℕ) : ℝ)/3) ((W : ℝ)*(1-q)/3)
          have hn : 0 ≤ (W : ℝ)*ε := by positivity
          nlinarith only [h,htri,hcent,hn]
      calc
        _ ≤ ∑ C ∈ kernelNominalRows (W-l), (if ∃ j : Fin 3, (W : ℝ)*(ε/2) < |(C j : ℝ)-((W-l : ℕ) : ℝ)/3|
            then kernelMultinomialWeight (W-l) C else 0) := by
          apply Finset.sum_le_sum
          intro C _
          by_cases hc : kernelReferenceRowBad W q ε ⟨l,C⟩
          · simp [hc,hIncl C hc]
          · rw [ite_eq_right hc]
            split <;> simp [kernelMultinomialWeight_nonneg]
        _ ≤ 6*Real.exp (-(W : ℝ)*(ε/2)^2/4) :=
          sum_kernelCells_large W (W-l) (Nat.sub_le _ _) (ε/2) (by positivity) (by linarith)
        _ = _ := by rw [show -(W : ℝ)*(ε/2)^2/4 = -(W : ℝ)*ε^2/16 by ring]
  unfold kernelReferenceRowStates
  rw [Finset.sum_sigma]
  simp only [Bool.false_eq_true,ite_false,Nat.sub_zero,kernelReferenceRowWeight]
  have hfactor (l : ℕ) :
      ∑ C ∈ kernelNominalRows (W-l), (if kernelReferenceRowBad W q ε ⟨l,C⟩ then
        P l * kernelMultinomialWeight (W-l) C else 0) =
      P l * ∑ C ∈ kernelNominalRows (W-l), (if kernelReferenceRowBad W q ε ⟨l,C⟩ then
        kernelMultinomialWeight (W-l) C else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro C _
    split_ifs <;> simp
  calc
    _ = ∑ l ∈ Finset.range W, P l * ∑ C ∈ kernelNominalRows (W-l),
      (if kernelReferenceRowBad W q ε ⟨l,C⟩ then kernelMultinomialWeight (W-l) C else 0) :=
      Finset.sum_congr rfl (fun l _ ↦ hfactor l)
    _ ≤ ∑ l ∈ Finset.range W, P l*((if badL l then 1 else 0)+6*em) :=
      Finset.sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_left (hInner l hl) (hP l)
    _ = (∑ l ∈ Finset.range W, if badL l then P l else 0) + (6*em)*(∑ l ∈ Finset.range W, P l) := by
      simp_rw [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,mul_ite,mul_one,mul_zero]
      ac_rfl
    _ ≤ 2*Real.exp (-(W : ℝ)*ε^2/4) + 6*em := by
      apply add_le_add (truncatedPoisson_scaled_absTail_le W W q ε hq hq' hε hε')
      exact (mul_le_mul_of_nonneg_left (truncatedPoisson_sum_le_one W t (by unfold t; positivity)) (by positivity)).trans_eq (mul_one _)
    _ ≤ _ := by
      have he : Real.exp (-(W : ℝ)*ε^2/4) ≤ em := by
        unfold em
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_nonneg (Nat.cast_nonneg W : 0 ≤ (W : ℝ)) (sq_nonneg ε)]
      linarith only [he]

end NHBandPoisson
