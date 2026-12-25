module

public import NHBandPoisson.PoissonBufferReference

/-! The two exceptional rows have zero forced count. Every other row uses
the balanced multinomial bound. This costs only exp(8 W) for the two ends. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


def probeBufferBase (W : ℕ) : ℝ := Real.exp (-11)/((W:ℝ)+1)^4

theorem probeBufferBase_bounds (W : ℕ) : 0 < probeBufferBase W ∧ probeBufferBase W ≤ 1 := by
  unfold probeBufferBase
  exact ⟨by positivity,(div_le_one (by positivity)).mpr ((Real.exp_le_one_iff.mpr
    (by norm_num : (-11:ℝ)≤0)).trans (one_le_pow₀ (by simp)))⟩

private theorem probeBuffer_edge_cost {q : ℝ} (hq : q≤1) {a : ℕ} (ha : a≤W)
    (C : Fin 3 → ℕ) (hC : ∑ j,C j=a) :
    probeBufferBase W * Real.exp (-(4*(W:ℝ))) ≤
      kernelPoissonWeight ((W:ℝ)*q) 0 * kernelMultinomialWeight a C := by
  have hm : Real.exp (-(3*(W:ℝ))) ≤ kernelMultinomialWeight a C := by
    refine le_trans ?_ (kernelMultinomialWeight_ge_uniform_base a C hC)
    have h : Real.exp (-3) ≤ (1/3:ℝ) := by
      rw [Real.exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num : (0:ℝ)<3) (by linarith [Real.add_one_le_exp 3])
    rw [show -(3*(W:ℝ))=(W:ℝ)*(-3) by ring,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_nonneg _) h _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) ha)
  have hp : Real.exp (-(W:ℝ)) ≤ kernelPoissonWeight ((W:ℝ)*q) 0 := by
    simp only [kernelPoissonWeight,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,div_one]
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_of_le_one_right (by positivity) hq))
  refine (mul_le_of_le_one_left (Real.exp_nonneg _) (probeBufferBase_bounds W).2).trans ?_
  apply le_trans _ (mul_le_mul hp hm (Real.exp_nonneg _) ((Real.exp_nonneg _).trans hp))
  rw [← Real.exp_add]
  exact le_of_eq (by congr 1; ring)

private theorem probeBuffer_flat_cost (hw : 0<W) {q : ℝ} (hq : 0≤q) (hq' : q<1)
    {a : ℕ} (ha : a=W-kernelBalancedLevel W q)
    (C : Fin 3 → ℕ) (hC : ∑ j,C j=a) (h0 : C 0=a/3) (h2 : C 2=a/3) :
    probeBufferBase W ≤ kernelPoissonWeight ((W:ℝ)*q) (kernelBalancedLevel W q) *
      kernelMultinomialWeight a C := by
  let L := kernelBalancedLevel W q
  have hp : Real.exp (-2)/((W:ℝ)+1) ≤ kernelPoissonWeight ((W:ℝ)*q) L := by
    refine le_trans ?_ (kernelPoissonWeight_floor_lower ((W:ℝ)*q) L
      (Nat.floor_le (by positivity)) (Nat.lt_floor_add_one _).le)
    have hL : (L:ℝ)≤W := by exact_mod_cast (kernelBalancedLevel_le hw hq hq').trans (Nat.sub_le _ _)
    exact div_le_div₀ (Real.exp_pos _).le le_rfl (by positivity) (add_le_add hL le_rfl)
  have hNear (j : Fin 3) : (C j:ℝ) ≤ (a:ℝ)/3+2 := by
    have hSum := hC
    rw [Fin.sum_univ_three] at hSum
    have h : 3*C j ≤ a+6 := by
      fin_cases j
      · change 3*C 0≤a+6
        omega
      · change 3*C 1≤a+6
        omega
      · change 3*C 2≤a+6
        omega
    have h' : 3*(C j:ℝ) ≤ (a:ℝ)+6 := by exact_mod_cast h
    linarith
  have hA : (a:ℝ)≤W := by exact_mod_cast (ha.le.trans (Nat.sub_le _ _))
  have hm : Real.exp (-9)/((W:ℝ)+1)^3 ≤ kernelMultinomialWeight a C :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) (add_le_add hA le_rfl) _)).trans
        (kernelMultinomialWeight_nearBalanced_lower a C hC hNear)
  refine le_trans ?_ (mul_le_mul hp hm (by positivity) ((by positivity :
    0 ≤ Real.exp (-2)/((W:ℝ)+1)).trans hp))
  rw [div_mul_div_comm,← Real.exp_add,probeBufferBase]
  norm_num
  exact le_of_eq (by ring)

theorem probeBuffer_reference_lower (hw : 0<W) (r : Fin (n+1)) {q : ℝ} (hq : 0≤q) (hq' : q<1)
    (e f : Fin n) (hr : r∉growingDensityPinnedWindowBetween e f)
    (x v : KernelFullTable n) (hv : v∈growingDensityPinnedFeasibleTables W r)
    (hEnd : ∀ i, i=e.succ ∨ i=f.castSucc → v.1 i=0)
    (hMid : ∀ i, ¬(i=e.succ ∨ i=f.castSucc) →
      v.1 i=(growingDensityPinnedWindowWitness W r q (growingDensityPinnedWindowBetween e f) x).1 i ∧
      ∀ j,v.2 i j=(growingDensityPinnedWindowWitness W r q (growingDensityPinnedWindowBetween e f) x).2 i j) :
    let R := growingDensityPinnedWindowBetween e f
    (probeBufferBase W)^R.card * Real.exp (-(8*(W:ℝ))) ≤
      growingDensityPinnedWindowReferenceProduct W r q R v := by
  classical
  intro R
  let A := growingDensityPinnedTableCapacity W r v.1
  let C (i : Fin (n+1)) := pathNominalRow v.2 i
  let K := ({e.succ,f.castSucc} : Finset (Fin (n+1)))
  let d (i : Fin (n+1)) := if i∈K then Real.exp (-(4*(W:ℝ))) else 1
  obtain ⟨hRow,_,hS⟩ := (mem_canonicalSupportedTables _ _ OpenAdjacent _).mp (Finset.mem_sigma.mp hv).2
  have hC (i) : ∑ j,C i j=A i := (sum_pathNominalRow v.2 i (hS i)).trans (hRow i)
  have hD : Real.exp (-(8*(W:ℝ))) ≤ ∏ i∈R,d i := by
    have hCard : (R.filter fun i ↦ i∈K).card ≤ 2 :=
      (Finset.card_le_card (show (R.filter fun i ↦ i∈K)⊆K from
        fun i hi ↦ (Finset.mem_filter.mp hi).2)).trans (Finset.card_le_two)
    unfold d
    rw [← Finset.prod_filter,Finset.prod_const,← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h' : ((R.filter fun i ↦ i∈K).card:ℝ)≤2 := by exact_mod_cast hCard
    nlinarith only [mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg W : (0:ℝ)≤W)]
  calc
    _ ≤ (probeBufferBase W)^R.card * ∏ i∈R,d i :=
      mul_le_mul_of_nonneg_left hD (pow_nonneg (probeBufferBase_bounds W).1.le _)
    _ = ∏ i∈R,probeBufferBase W*d i := by rw [Finset.prod_mul_distrib,Finset.prod_const]
    _ ≤ _ := by
      apply Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (probeBufferBase_bounds W).1.le
        (by unfold d; split <;> positivity))
      intro i hi
      by_cases h : i=e.succ ∨ i=f.castSucc
      · rw [hEnd i h,show d i=Real.exp (-(4*(W:ℝ))) by simp [d,K,h]]
        exact probeBuffer_edge_cost hq'.le ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) _ (hC i)
      rw [show d i=1 by simp [d,K,h],mul_one]
      have hn : i≠r := by intro he; exact hr (he ▸ hi)
      have hl : v.1 i=kernelBalancedLevel W q := by
        rw [(hMid i h).1]
        exact ite_eq_left hi
      have ha : A i=W-kernelBalancedLevel W q := by
        simp [A,growingDensityPinnedTableCapacity,hl,hn]
      have hc (j : Fin 3) (hj : j ≠ 1) : C i j=A i/3 := by
        obtain ⟨h0,hN⟩ := growingDensityPinnedWindowBetween_interior e f i hi
        have hS' (k : Fin 3) : k∈openPathSlots i := by fin_cases k <;> simp [openPathSlots,h0,hN]
        have hne : i≠pathNominalColumn i j := by
          intro hh
          exact hj (pathNominalColumn_injective_onSlots i j 1 (hS' j) (hS' 1)
            (hh.symm.trans (by simp [pathNominalColumn])))
        have hAdj := pathNominalColumn_adjacent i j (hS' j)
        obtain ⟨a,hInc,hVal⟩ := growingDensityPinnedWindowWitness_offDiag W r q R x i
          (pathNominalColumn i j) (hAdj.resolve_left hne)
        have hA : growingDensityPinnedWindowEdge R a := by
          have hi' := mem_growingDensityPinnedWindowBetween.mp hi
          have h1 : i.val ≠ e.val+1 ∧ i.val ≠ f.val := by
            simpa only [Fin.ext_iff,Fin.val_succ,Fin.val_castSucc,not_or] using h
          rcases hInc with hInc|hInc <;> have hiA := congrArg Fin.val hInc <;>
            simp only [growingDensityPinnedWindowEdge,R,mem_growingDensityPinnedWindowBetween,
              Fin.val_castSucc,Fin.val_succ] at * <;> omega
        simp only [C,pathNominalRow,ite_eq_left (hS' j),(hMid i h).2,ha]
        exact hVal.trans (ite_eq_left hA)
      rw [hl]
      exact probeBuffer_flat_cost hw hq hq' ha (C i) (hC i) (hc 0 (by decide)) (hc 2 (by decide))

end NHBandPoisson

