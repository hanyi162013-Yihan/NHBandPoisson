module

public import NHBandPoisson.FiniteGinibreMarginalLaw

/-! Marginal laws of arbitrary distinct labels in the finite Ginibre ensemble. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

set_option maxHeartbeats 2000000 in
theorem map_finiteGinibreRawMeasure_embedding
    (N j k : ℕ) (hj : j ≤ N) (e : Fin k ↪ Fin j) :
    (finiteGinibreRawMeasure N j).map (fun x : Fin j → ℂ ↦ x ∘ e) =
      ((N-k).descFactorial (j-k) : ℝ≥0∞) • finiteGinibreRawMeasure N k := by
  induction j generalizing k with
  | zero =>
    have h := Fintype.card_le_of_embedding e
    have hk : k = 0 := by simpa only [Fintype.card_fin,Nat.le_zero] using h
    subst k
    have he : (fun x : Fin 0 → ℂ ↦ x ∘ e) = id := by
      funext x i
      exact Fin.elim0 i
    rw [he,Measure.map_id]
    simp
  | succ j ih =>
    have hk : k ≤ j+1 := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding e
    by_cases he : k = j+1
    · subst k
      let p : Equiv.Perm (Fin (j+1)) :=
        Equiv.ofBijective e ⟨e.injective,Finite.surjective_of_injective e.injective⟩
      have hm := (measurePreserving_perm_finiteGinibreRawMeasure N p).map_eq
      change (finiteGinibreRawMeasure N (j+1)).map (fun x : Fin (j+1) → ℂ ↦ x ∘ e) = _ at hm
      rw [hm]
      simp
    · have hkj : k ≤ j := Nat.lt_succ_iff.mp (lt_of_le_of_ne hk he)
      have hNS : ¬ Function.Surjective e := by
        intro hSurj
        have h := Fintype.card_le_of_surjective e hSurj
        simp only [Fintype.card_fin] at h
        omega
      obtain ⟨a,ha⟩ := not_forall.mp hNS
      let p := Equiv.swap (0 : Fin (j+1)) a
      have hp (i : Fin k) : p (e i) ≠ 0 := by
        intro h
        apply ha
        refine ⟨i,p.injective ?_⟩
        exact h.trans (Equiv.swap_apply_right 0 a).symm
      let e₀ : Fin k ↪ Fin j :=
        ⟨fun i ↦ (p (e i)).pred (hp i), fun a b h ↦ by
          have he := congrArg Fin.succ h
          rw [Fin.succ_pred,Fin.succ_pred] at he
          exact e.injective (p.injective he)⟩
      let f (x : Fin (j+1) → ℂ) := x ∘ p
      let t (x : Fin (j+1) → ℂ) := x ∘ Fin.succ
      let g (x : Fin j → ℂ) := x ∘ e₀
      have hf : MeasurePreserving f (finiteGinibreRawMeasure N (j+1))
          (finiteGinibreRawMeasure N (j+1)) := measurePreserving_perm_finiteGinibreRawMeasure N p
      have ht : Measurable t := Measurable.of_eval (fun i ↦ measurable_pi_apply i.succ)
      have hg : Measurable g := Measurable.of_eval (fun i ↦ measurable_pi_apply (e₀ i))
      have hCompose : (fun x : Fin (j+1) → ℂ ↦ x ∘ e) = g ∘ t ∘ f := by
        funext x i
        change x (e i) = x (p ((e₀ i).succ))
        change x (e i) = x (p ((p (e i)).pred (hp i)).succ)
        rw [Fin.succ_pred,Equiv.swap_apply_self]
      rw [hCompose,← Measure.map_map hg (ht.comp hf.measurable),← Measure.map_map ht hf.measurable,
        hf.map_eq]
      have hT : (finiteGinibreRawMeasure N (j+1)).map t = ((N-j : ℕ) : ℝ≥0∞) • finiteGinibreRawMeasure N j :=
        map_finiteGinibreRawMeasure_tail N j (Nat.le_of_succ_le hj)
      have hG : (finiteGinibreRawMeasure N j).map g =
          ((N-k).descFactorial (j-k) : ℝ≥0∞) • finiteGinibreRawMeasure N k :=
        ih k (Nat.le_of_succ_le hj) e₀
      rw [hT,Measure.map_smul _ hg.aemeasurable,hG,smul_smul]
      have h₀ : j+1-k = j-k+1 := by omega
      have h₁ : N-k-(j-k) = N-j := by omega
      rw [h₀,Nat.descFactorial_succ,h₁,Nat.cast_mul]

theorem finiteGinibreTupleLaw_eq_smul (N : ℕ) :
    finiteGinibreTupleLaw N = (N.factorial : ℝ≥0∞)⁻¹ • finiteGinibreRawMeasure N N := by
  unfold finiteGinibreTupleLaw finiteGinibreRawMeasure
  have hm : Measurable (fun x : Fin N → ℂ ↦ ENNReal.ofReal (finiteGinibreDensity N x)) :=
    ENNReal.measurable_ofReal.comp (continuous_finiteGinibreDensity N N).measurable
  exact withDensity_smul (μ := volume) _ hm

theorem map_finiteGinibreTupleLaw_embedding
    (N k : ℕ) (e : Fin k ↪ Fin N) :
    (finiteGinibreTupleLaw N).map (fun x : Fin N → ℂ ↦ x ∘ e) =
      (((N-k).factorial : ℝ≥0∞) / (N.factorial : ℝ≥0∞)) • finiteGinibreRawMeasure N k := by
  have hm : Measurable (fun x : Fin N → ℂ ↦ x ∘ e) :=
    Measurable.of_eval (fun i ↦ measurable_pi_apply (e i))
  rw [finiteGinibreTupleLaw_eq_smul,Measure.map_smul _ hm.aemeasurable,
    map_finiteGinibreRawMeasure_embedding N N k le_rfl e,Nat.descFactorial_self,smul_smul,
    div_eq_mul_inv,mul_comm]

end NHBandPoisson
