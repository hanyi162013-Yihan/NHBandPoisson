module

public import NHBandPoisson.RealPolynomialOrthogonalMoment
public import NHBandPoisson.RealPolynomialWeightedMoments
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Order.Interval.Set.Infinite

/-! A sign test using the odd-multiplicity roots in the support interval
forces every root of the orthogonal polynomial to be simple and interior. -/

public noncomputable section

open Function Polynomial Set

namespace NHBandPoisson

private theorem eval_mul_eval_nonneg_of_roots_eq_zero {p : ℝ[X]}
    (hp : p ≠ 0) (hRoots : p.roots = 0) (s t : ℝ) :
    0 ≤ p.eval s*p.eval t := by
  have hN (x : ℝ) : p.eval x ≠ 0 := by
    intro hx
    have h := (mem_roots hp).mpr hx
    rw [hRoots] at h
    exact Multiset.notMem_zero _ h
  have he (u v : ℝ) (huv : u ≤ v) : 0 ≤ p.eval u*p.eval v := by
    by_contra! h
    rcases mul_neg_iff.mp h with hSign | hSign
    · obtain ⟨x,_,hx⟩ := intermediate_value_Icc' huv p.continuous.continuousOn
        (show (0:ℝ) ∈ Icc (p.eval v) (p.eval u) from ⟨hSign.2.le,hSign.1.le⟩)
      exact hN x hx
    · obtain ⟨x,_,hx⟩ := intermediate_value_Icc huv p.continuous.continuousOn
        (show (0:ℝ) ∈ Icc (p.eval u) (p.eval v) from ⟨hSign.1.le,hSign.2.le⟩)
      exact hN x hx
  rcases le_total s t with h | h
  · exact he s t h
  · rw [mul_comm]
    exact he t s h

set_option maxHeartbeats 2600000 in
theorem exists_simple_interior_roots_of_orthogonal_polynomial
    {a b : ℝ} (hab : a < b) (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hL : ∀ f : ℝ[X], f ≠ 0 → (∀ x ∈ Ioo a b, 0 ≤ f.eval x) → 0 < L f)
    {p : ℝ[X]} (hp : p.Monic)
    (hOrth : ∀ q : ℝ[X], q.degree < p.natDegree → L (p*q) = 0) :
    ∃ S : Finset ℝ, S.card = p.natDegree ∧ (∀ t ∈ S, t ∈ Ioo a b) ∧
      p = ∏ t ∈ S, (X-C t) := by
  classical
  let R := p.roots.toFinset
  let m (r : ℝ) := p.roots.count r
  let S := R.filter (fun r ↦ r ∈ Ioo a b ∧ Odd (m r))
  let q := ∏ r ∈ S, (X-C r)
  obtain ⟨A,hA,_,hAR⟩ := p.exists_prod_multiset_X_sub_C_mul
  have hA₀ : A ≠ 0 := by intro h; rw [h,mul_zero] at hA; exact hp.ne_zero hA.symm
  let M (r : ℝ) := m r+if r ∈ S then 1 else 0
  have hEval (t : ℝ) : (p*q).eval t = A.eval t*(∏ r ∈ R, (t-r)^(M r)) := by
    have hP : p.eval t = (∏ r ∈ R, (t-r)^(m r))*A.eval t := by
      rw [← hA,eval_mul,Finset.prod_multiset_map_count,eval_prod]
      simp only [R,m,eval_pow,eval_sub,eval_X,eval_C]
    have hQ : q.eval t = ∏ r ∈ R, (t-r)^(if r ∈ S then 1 else 0 : ℕ) := by
      unfold q
      rw [eval_prod]
      simp only [eval_sub,eval_X,eval_C]
      rw [show (∏ r ∈ R, (t-r)^(if r ∈ S then 1 else 0 : ℕ)) =
          ∏ r ∈ R, (if r ∈ Ioo a b ∧ Odd (m r) then t-r else 1) by
        apply Finset.prod_congr rfl
        intro r hr
        by_cases h : r ∈ Ioo a b ∧ Odd (m r)
        · have hS : r ∈ S := Finset.mem_filter.mpr ⟨hr,h⟩
          rw [if_pos hS,if_pos h,pow_one]
        · have hS : r ∉ S := fun he ↦ h (Finset.mem_filter.mp he).2
          rw [if_neg hS,if_neg h,pow_zero],
        ← Finset.prod_filter]
    rw [eval_mul,hP,hQ,mul_comm _ (A.eval t),mul_assoc,← Finset.prod_mul_distrib]
    simp only [M,pow_add]
  have hPair (s t : ℝ) (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
      0 ≤ (p*q).eval s*(p*q).eval t := by
    rw [hEval s,hEval t,mul_mul_mul_comm,← Finset.prod_mul_distrib]
    apply mul_nonneg (eval_mul_eval_nonneg_of_roots_eq_zero hA₀ hAR s t)
    apply Finset.prod_nonneg
    intro r hr
    by_cases h : r ∈ Ioo a b
    · have hm : Even (M r) := by
        by_cases hOdd : Odd (m r)
        · have hS : r ∈ S := Finset.mem_filter.mpr ⟨hr,h,hOdd⟩
          change Even (m r+if r ∈ S then 1 else 0)
          rw [if_pos hS,Nat.even_add_one]
          exact Nat.not_even_iff_odd.mpr hOdd
        · have hS : r ∉ S := fun he ↦ hOdd (Finset.mem_filter.mp he).2.2
          simpa only [M,hS,ite_false,add_zero] using (Nat.not_odd_iff_even.mp hOdd)
      exact mul_nonneg (hm.pow_nonneg _) (hm.pow_nonneg _)
    · rw [← mul_pow]
      apply pow_nonneg
      by_cases ha : a < r
      · have hb : b ≤ r := le_of_not_gt (fun hb ↦ h ⟨ha,hb⟩)
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hs.2.le.trans hb))
          (sub_nonpos.mpr (ht.2.le.trans hb))
      · exact mul_nonneg (sub_nonneg.mpr ((le_of_not_gt ha).trans hs.1.le))
          (sub_nonneg.mpr ((le_of_not_gt ha).trans ht.1.le))
  have hCard : p.natDegree ≤ S.card := by
    by_contra! h
    have hq : q.Monic := monic_prod_X_sub_C id S
    have hqd : q.natDegree = S.card := by
      unfold q
      rw [Finset.prod_eq_multiset_prod,natDegree_multiset_prod_X_sub_C_eq_card]
      rfl
    have hZero := hOrth q (by rw [degree_eq_natDegree hq.ne_zero,hqd]; exact WithBot.coe_lt_coe.mpr h)
    have hPq : p*q ≠ 0 := mul_ne_zero hp.ne_zero hq.ne_zero
    have hX : ∃ x ∈ Ioo a b, (p*q).eval x ≠ 0 := by
      by_contra! he
      exact (Set.Ioo_infinite hab) ((finite_setOfPred_isRoot hPq).subset (fun x hx ↦ he x hx))
    obtain ⟨x,hx,hxq⟩ := hX
    rcases lt_or_gt_of_ne hxq with hNeg | hPos
    · have hneg : ∀ t ∈ Ioo a b, 0 ≤ (-(p*q)).eval t := by
        intro t ht
        rw [eval_neg]
        have hh := hPair x t hx ht
        exact neg_nonneg.mpr (nonpos_of_mul_nonneg_right hh hNeg)
      have he := hL (-(p*q)) (neg_ne_zero.mpr hPq) hneg
      rw [map_neg,hZero,neg_zero] at he
      exact lt_irrefl _ he
    · have hpos : ∀ t ∈ Ioo a b, 0 ≤ (p*q).eval t := by
        intro t ht
        exact nonneg_of_mul_nonneg_right (hPair x t hx ht) hPos
      have he := hL (p*q) hPq hpos
      rw [hZero] at he
      exact lt_irrefl _ he
  have hSR : S ⊆ R := Finset.filter_subset _ _
  have hR : R.card ≤ p.roots.card := Multiset.toFinset_card_le _
  have hCard' : p.roots.card = p.natDegree :=
    le_antisymm (card_roots' p) (hCard.trans ((Finset.card_le_card hSR).trans hR))
  have hSC : S.card = p.natDegree :=
    le_antisymm ((Finset.card_le_card hSR).trans (hR.trans (card_roots' p))) hCard
  have hRC : R.card = p.roots.card := le_antisymm hR ((hCard'.le.trans hCard).trans (Finset.card_le_card hSR))
  have hEq : S = R := Finset.eq_of_subset_of_card_le hSR
    (by rw [hRC,hCard',hSC])
  have hN := Multiset.toFinset_card_eq_card_iff_nodup.mp hRC
  refine ⟨S,hSC,fun t ht ↦ (Finset.mem_filter.mp ht).2.1,?_⟩
  rw [hEq,Finset.prod_eq_multiset_prod]
  change p = (p.roots.dedup.map (fun r ↦ X-C r)).prod
  rw [hN.dedup]
  exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp hCard').symm

end NHBandPoisson
