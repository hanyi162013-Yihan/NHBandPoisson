module

public import NHBandPoisson.KernelReferenceBadRow

/-! The missing label shifts the multinomial center by at most
one third of a count. The same reference tail applies at the pin. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

private theorem sum_growingDensityPinnedCells_large (W A : ℕ) (hA : A≤W) (ε : ℝ)
    (hε : 0≤ε) (hε' : ε≤2) :
    (∑ C∈kernelNominalRows A,
      if ∃ j : Fin 3, (W:ℝ)*ε < |(C j:ℝ)-(A:ℝ)/3| then kernelMultinomialWeight A C else 0) ≤
        6*Real.exp (-(W:ℝ)*ε^2/4) := by
  let E (C : Fin 3 → ℕ) (j : Fin 3) := (W:ℝ)*ε < |(C j:ℝ)-(A:ℝ)/3|
  let m := kernelMultinomialWeight A
  have h (C : Fin 3 → ℕ) : (if ∃ j,E C j then m C else 0)≤∑ j,if E C j then m C else 0 := by
    have hn (j : Fin 3) : 0≤(if E C j then m C else 0) := by split <;> simp [m,kernelMultinomialWeight_nonneg]
    by_cases h : ∃ j,E C j
    · rw [ite_eq_left h]
      obtain ⟨j,hj⟩ := h
      simpa only [ite_eq_left hj] using Finset.single_le_sum (fun i _ ↦ hn i) (Finset.mem_univ j)
    · rw [ite_eq_right h]
      exact Finset.sum_nonneg fun i _ ↦ hn i
  calc
    _ ≤ ∑ C∈kernelNominalRows A,∑ j,if E C j then m C else 0 := Finset.sum_le_sum fun C _ ↦ h C
    _ = ∑ j,∑ C∈kernelNominalRows A,if E C j then m C else 0 := Finset.sum_comm
    _ ≤ ∑ _j : Fin 3,2*Real.exp (-(W:ℝ)*ε^2/4) := Finset.sum_le_sum fun j _ ↦
      kernelMultinomial_scaled_absTail_le A W hA ε hε hε' j
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem sum_growingDensityPinnedReferenceRowBad_le (W : ℕ) (pin : Bool) (q ε : ℝ)
    (hq : 0≤q) (hq' : q≤1) (hε : 0≤ε) (hε' : ε≤2) (hlarge : 2≤(W:ℝ)*ε) :
    (∑ x∈kernelReferenceRowStates W pin,
      if kernelReferenceRowBad W q ε x then kernelReferenceRowWeight W pin q x else 0) ≤
        8*Real.exp (-(W:ℝ)*ε^2/16) := by
  let t := (W:ℝ)*q
  let P := kernelPoissonWeight t
  let em := Real.exp (-(W:ℝ)*ε^2/16)
  let s : ℕ := if pin then 1 else 0
  let A (l : ℕ) := W-s-l
  let badL (l : ℕ) : Prop := (W:ℝ)*ε < |(l:ℝ)-t|
  have hP (l : ℕ) : 0≤P l := by unfold P kernelPoissonWeight t; positivity
  have hs : s≤1 := by unfold s; split <;> omega
  have hInner (l : ℕ) (hl : l∈Finset.range W) :
      (∑ C∈kernelNominalRows (A l),if kernelReferenceRowBad W q ε ⟨l,C⟩
        then kernelMultinomialWeight (A l) C else 0) ≤ (if badL l then 1 else 0)+6*em := by
    by_cases hb : badL l
    · have hAll (C : Fin 3 → ℕ) : kernelReferenceRowBad W q ε ⟨l,C⟩ := Or.inl hb
      simp only [hAll,ite_true,ite_eq_left hb,sum_kernelMultinomialWeight]
      exact le_add_of_nonneg_right (by unfold em; positivity)
    · rw [ite_eq_right hb,zero_add]
      have hclose : |(l:ℝ)-t|≤(W:ℝ)*ε := le_of_not_gt hb
      have hlt := Finset.mem_range.mp hl
      have hCast : (A l:ℝ)=(W:ℝ)-(s:ℝ)-(l:ℝ) := by
        unfold A
        rw [Nat.cast_sub (show l≤W-s by omega),Nat.cast_sub (show s≤W by omega)]
      have hcent : |(A l:ℝ)/3-(W:ℝ)*(1-q)/3|≤(W:ℝ)*(ε/2) := by
        rw [hCast,show ((W:ℝ)-(s:ℝ)-(l:ℝ))/3-(W:ℝ)*(1-q)/3=(t-(l:ℝ)-(s:ℝ))/3 by unfold t; ring,
          abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤3)]
        have hh := abs_sub (t-(l:ℝ)) (s:ℝ)
        have hs' : (s:ℝ)≤1 := by exact_mod_cast hs
        rw [abs_sub_comm t,show |(s:ℝ)|=(s:ℝ) from abs_of_nonneg (Nat.cast_nonneg s)] at hh
        nlinarith only [hh,hclose,hs',hlarge]
      have hIncl (C : Fin 3 → ℕ) (hc : kernelReferenceRowBad W q ε ⟨l,C⟩) :
          ∃ j : Fin 3, (W:ℝ)*(ε/2) < |(C j:ℝ)-(A l:ℝ)/3| := by
        rcases hc with h|⟨j,h⟩
        · exact (hb h).elim
        · refine ⟨j,?_⟩
          have htri := abs_sub_le (C j:ℝ) ((A l:ℝ)/3) ((W:ℝ)*(1-q)/3)
          nlinarith only [h,htri,hcent]
      calc
        _ ≤ ∑ C∈kernelNominalRows (A l),
            if ∃ j : Fin 3, (W:ℝ)*(ε/2) < |(C j:ℝ)-(A l:ℝ)/3|
            then kernelMultinomialWeight (A l) C else 0 := by
          apply Finset.sum_le_sum
          intro C _
          by_cases hc : kernelReferenceRowBad W q ε ⟨l,C⟩
          · simp [hc,hIncl C hc]
          · rw [ite_eq_right hc]
            split <;> simp [kernelMultinomialWeight_nonneg]
        _ ≤ 6*Real.exp (-(W:ℝ)*(ε/2)^2/4) :=
          sum_growingDensityPinnedCells_large W (A l) ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
            (ε/2) (by positivity) (by linarith)
        _ = _ := by rw [show -(W:ℝ)*(ε/2)^2/4=-(W:ℝ)*ε^2/16 by ring]
  unfold kernelReferenceRowStates
  rw [Finset.sum_sigma]
  unfold kernelReferenceRowWeight
  have hfactor (l : ℕ) :
      (∑ C∈kernelNominalRows (A l),if kernelReferenceRowBad W q ε ⟨l,C⟩ then
        P l*kernelMultinomialWeight (A l) C else 0) =
      P l*∑ C∈kernelNominalRows (A l),if kernelReferenceRowBad W q ε ⟨l,C⟩ then
        kernelMultinomialWeight (A l) C else 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun C _ ↦ by split_ifs <;> simp)
  calc
    _ = ∑ l∈Finset.range W,P l*∑ C∈kernelNominalRows (A l),
        if kernelReferenceRowBad W q ε ⟨l,C⟩ then kernelMultinomialWeight (A l) C else 0 :=
        Finset.sum_congr rfl fun l _ ↦ hfactor l
    _ ≤ ∑ l∈Finset.range W,P l*((if badL l then 1 else 0)+6*em) :=
        Finset.sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_left (hInner l hl) (hP l)
    _ = (∑ l∈Finset.range W,if badL l then P l else 0)+(6*em)*(∑ l∈Finset.range W,P l) := by
      simp_rw [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,mul_ite,mul_one,mul_zero]
      ac_rfl
    _ ≤ 2*Real.exp (-(W:ℝ)*ε^2/4)+6*em := by
      apply add_le_add (truncatedPoisson_scaled_absTail_le W W q ε hq hq' hε hε')
      exact (mul_le_mul_of_nonneg_left (truncatedPoisson_sum_le_one W t (by unfold t; positivity)) (by positivity)).trans_eq (mul_one _)
    _ ≤ _ := by
      have h := Real.exp_le_exp.mpr (show -(W:ℝ)*ε^2/4≤-(W:ℝ)*ε^2/16 by
        nlinarith only [mul_nonneg (Nat.cast_nonneg W : 0≤(W:ℝ)) (sq_nonneg ε)])
      linarith only [h,show em=Real.exp (-(W:ℝ)*ε^2/16) from rfl]

end NHBandPoisson
