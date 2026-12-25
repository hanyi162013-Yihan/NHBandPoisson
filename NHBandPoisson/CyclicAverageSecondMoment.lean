module

public import NHBandPoisson.FiniteAverageSecondMoment

/-! For a cyclically stationary family, the second moment of its
average is the average of the two-point moments from one site. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

set_option maxHeartbeats 5000000 in
theorem integral_cyclicAverage_sq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {L : ℕ} [NeZero L]
    (F : Fin L → Ω → ℝ) (hF : ∀ i, Measurable (F i)) {B : ℝ} (hB : 0 ≤ B)
    (hFB : ∀ i x, |F i x| ≤ B)
    (hCov : ∀ i j : Fin L, (∫ x, F i x*F (i+j) x ∂μ) = ∫ x, F 0 x*F j x ∂μ) :
    (∫ x, (((L:ℝ)⁻¹)*(∑ i, F i x))^2 ∂μ) =
      ((L:ℝ)⁻¹)*(∑ j : Fin L, ∫ x, F 0 x*F j x ∂μ) := by
  let I (i j : Fin L) := ∫ x, F i x*F j x ∂μ
  rw [integral_finAverage_sq μ F hF hB hFB]
  change ((L:ℝ)⁻¹)^2*(∑ i, ∑ j, I i j) = _
  have hShift (i : Fin L) : (∑ j, I i j) = ∑ j, I 0 j := by
    rw [← Equiv.sum_comp (Equiv.addLeft i) (I i)]
    exact Finset.sum_congr rfl fun j _ ↦ hCov i j
  simp_rw [hShift,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hL : (L:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  field_simp [hL]
  rfl

theorem card_fin_near_left_le (L R : ℕ) :
    (Finset.univ.filter (fun j : Fin L ↦ j.val < R)).card ≤ R := by
  calc
    _ ≤ (Finset.range R).card := by
      apply Finset.card_le_card_of_injOn Fin.val
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i _ j _ hj
        exact Fin.ext hj
    _ = R := Finset.card_range R

theorem card_fin_near_right_le (L R : ℕ) :
    (Finset.univ.filter (fun j : Fin L ↦ L-j.val < R)).card ≤ R := by
  calc
    _ ≤ (Finset.range R).card := by
      apply Finset.card_le_card_of_injOn (fun j : Fin L ↦ L-j.val)
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i _ j _ hj
        apply Fin.ext
        have hi := i.isLt
        have hj' := j.isLt
        change L-i.val=L-j.val at hj
        omega
    _ = R := Finset.card_range R

theorem card_fin_near_boundary_le (L R : ℕ) :
    (Finset.univ.filter (fun j : Fin L ↦ j.val < R ∨ L-j.val < R)).card ≤ 2*R := by
  classical
  have he : Finset.univ.filter (fun j : Fin L ↦ j.val < R ∨ L-j.val < R) =
      (Finset.univ.filter (fun j : Fin L ↦ j.val < R)) ∪
      (Finset.univ.filter (fun j : Fin L ↦ L-j.val < R)) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
  rw [he]
  exact (Finset.card_union_le _ _).trans
    ((add_le_add (card_fin_near_left_le L R) (card_fin_near_right_le L R)).trans_eq (by omega))

theorem finAverage_le_of_separated_bound {L : ℕ} (hL : 0 < L)
    (R : ℕ) (F : Fin L → ℝ) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hF : ∀ j, F j ≤ B) (hTail : ∀ j, R ≤ j.val → R ≤ L-j.val → F j ≤ ε) :
    ((L:ℝ)⁻¹)*(∑ j, F j) ≤ ε+B*((2*R:ℕ):ℝ)/(L:ℝ) := by
  let A := Finset.univ.filter (fun j : Fin L ↦ j.val < R ∨ L-j.val < R)
  have hL' : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  have hF' (j : Fin L) : F j ≤ ε+(if j ∈ A then B else 0) := by
    by_cases h : j ∈ A
    · rw [ite_eq_left h]
      exact (hF j).trans (le_add_of_nonneg_left hε)
    · rw [ite_eq_right h,add_zero]
      have he : ¬ (j.val < R ∨ L-j.val < R) := by simpa only [A,Finset.mem_filter,Finset.mem_univ,true_and] using h
      exact hTail j (le_of_not_gt fun a ↦ he (Or.inl a)) (le_of_not_gt fun a ↦ he (Or.inr a))
  have hSum : (∑ j, F j) ≤ (L:ℝ)*ε+(A.card:ℝ)*B := by
    refine (Finset.sum_le_sum (fun j _ ↦ hF' j)).trans_eq ?_
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← Finset.sum_filter]
    have hEq : Finset.univ.filter (fun j ↦ j ∈ A) = A := by ext j; simp
    rw [hEq,Finset.sum_const,nsmul_eq_mul]
  have hA : (A.card:ℝ) ≤ ((2*R:ℕ):ℝ) := by exact_mod_cast card_fin_near_boundary_le L R
  refine (mul_le_mul_of_nonneg_left (hSum.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hA hB))) (inv_nonneg.mpr hL'.le)).trans_eq ?_
  field_simp [hL'.ne']


theorem exists_eventually_fin_separation_of_vanishing_far_selections
    (L : ℕ → ℕ) (F : ∀ n, Fin (L n) → ℝ)
    (hSeq : ∀ (ψ : ℕ → ℕ), Tendsto ψ atTop atTop →
      ∀ (j : ∀ b, Fin (L (ψ b))),
        Tendsto (fun b ↦ (j b).val) atTop atTop →
        Tendsto (fun b ↦ L (ψ b)-(j b).val) atTop atTop →
        Tendsto (fun b ↦ F (ψ b) (j b)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, ∀ᶠ n in atTop, ∀ j, R ≤ j.val → R ≤ L n-j.val → |F n j| < ε := by
  by_contra h
  have hBad (R : ℕ) : ∃ n, R ≤ n ∧ ∃ j : Fin (L n), R ≤ j.val ∧ R ≤ L n-j.val ∧ ε ≤ |F n j| := by
    have hR : ¬ (∀ᶠ n in atTop, ∀ j, R ≤ j.val → R ≤ L n-j.val → |F n j| < ε) :=
      fun he ↦ h ⟨R,he⟩
    rw [not_eventually] at hR
    obtain ⟨n,hn,hBad⟩ := (hR.and_eventually (eventually_ge_atTop R)).exists
    push Not at hn
    exact ⟨n,hBad,hn⟩
  choose ψ hψ j hJ hK hB using hBad
  have hTop (u : ℕ → ℕ) (hu : ∀ n, n ≤ u n) : Tendsto u atTop atTop :=
    tendsto_atTop_mono hu tendsto_id
  have hLim := hSeq ψ (hTop ψ hψ) j (hTop _ hJ) (hTop _ hK)
  obtain ⟨b,hb⟩ := (Metric.tendsto_nhds.mp hLim ε hε).exists
  rw [Real.dist_eq,sub_zero] at hb
  exact (not_lt_of_ge (hB b)) hb

end NHBandPoisson
