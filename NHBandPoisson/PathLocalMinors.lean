module

public import NHBandPoisson.ShareComparisons

/-! Positive residual minors when the exterior neighbor of a path endpoint
is absent. The slot labeled 1 is the current vertex. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

noncomputable def maskedShareNumerator (J : Finset (Fin 3)) (u v : ℝ) (j : Fin 3) : ℝ :=
  if j ∈ J then shareNumerator u v j else 0

noncomputable def maskedLocalShare (J : Finset (Fin 3)) (u v : ℝ) (j : Fin 3) : ℝ :=
  maskedShareNumerator J u v j / ∑ k, maskedShareNumerator J u v k

theorem maskedShareNumerator_nonneg (J : Finset (Fin 3)) (u v : ℝ) (j : Fin 3) :
    0 ≤ maskedShareNumerator J u v j := by
  unfold maskedShareNumerator
  split
  · exact (shareNumerator_pos _ _ _).le
  · exact le_rfl

theorem maskedShareDenominator_pos (J : Finset (Fin 3)) (hJ : J.Nonempty) (u v : ℝ) :
    0 < ∑ k, maskedShareNumerator J u v k := by
  obtain ⟨j,hj⟩ := hJ
  have hp : 0 < maskedShareNumerator J u v j := by
    rw [maskedShareNumerator, ite_eq_left hj]
    exact shareNumerator_pos u v j
  exact hp.trans_le (Finset.single_le_sum
    (fun k _ ↦ maskedShareNumerator_nonneg J u v k) (Finset.mem_univ j))

theorem maskedLocalShare_nonneg (J : Finset (Fin 3)) (u v : ℝ) (j : Fin 3) :
    0 ≤ maskedLocalShare J u v j :=
  div_nonneg (maskedShareNumerator_nonneg _ _ _ _)
    (Finset.sum_nonneg fun k _ ↦ maskedShareNumerator_nonneg _ _ _ k)

theorem maskedLocalShare_pos (J : Finset (Fin 3)) (u v : ℝ) {j : Fin 3} (hj : j ∈ J) :
    0 < maskedLocalShare J u v j := by
  unfold maskedLocalShare
  have hn : maskedShareNumerator J u v j = shareNumerator u v j := ite_eq_left hj
  rw [hn]
  exact div_pos (shareNumerator_pos _ _ _) (maskedShareDenominator_pos J ⟨j,hj⟩ u v)

private theorem maskedShareNumerator_le (J : Finset (Fin 3)) (u v u' v' : ℝ) (j : Fin 3) :
    maskedShareNumerator J u v j ≤
      Real.exp (|u-u'|+|v-v'|) * maskedShareNumerator J u' v' j := by
  unfold maskedShareNumerator
  by_cases h : j ∈ J
  · simpa only [ite_eq_left h] using shareNumerator_le u v u' v' j
  · simp [h]

theorem maskedLocalShare_le (J : Finset (Fin 3)) (hJ : J.Nonempty)
    (u v u' v' : ℝ) (j : Fin 3) :
    maskedLocalShare J u v j ≤
      Real.exp (2 * (|u-u'|+|v-v'|)) * maskedLocalShare J u' v' j := by
  let d := |u-u'|+|v-v'|
  let D := ∑ k, maskedShareNumerator J u v k
  let D' := ∑ k, maskedShareNumerator J u' v' k
  have hD : 0 < D := maskedShareDenominator_pos J hJ _ _
  have hD' : 0 < D' := maskedShareDenominator_pos J hJ _ _
  have hden : D' ≤ Real.exp d * D := by
    unfold D D'
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    simpa only [d, abs_sub_comm u' u, abs_sub_comm v' v] using maskedShareNumerator_le J u' v' u v k
  change maskedShareNumerator J u v j / D ≤ Real.exp (2*d) * (maskedShareNumerator J u' v' j / D')
  rw [← mul_div_assoc, div_le_div_iff₀ hD hD']
  calc
    _ ≤ (Real.exp d * maskedShareNumerator J u' v' j) * (Real.exp d * D) :=
      mul_le_mul (maskedShareNumerator_le J u v u' v' j) hden hD'.le
        (mul_nonneg (Real.exp_pos _).le (maskedShareNumerator_nonneg _ _ _ _))
    _ = _ := by
      have he : Real.exp (2*d) = Real.exp d * Real.exp d := by rw [two_mul, Real.exp_add]
      rw [he]
      ring

/-- Formula (C.4) with unavailable slots assigned share zero. -/
noncomputable def maskedReferenceLocalMinor (J : Finset (Fin 3)) (u v b q : ℝ)
    (E : Finset (Fin 3)) : ℝ :=
  (∏ j ∈ E, shareRootRatio u v j) *
    ((∑ j ∈ Eᶜ, maskedLocalShare J u v j) +
      b*q*maskedLocalShare J u v 1 * (∑ j ∈ E, maskedLocalShare J u v j))

theorem maskedReferenceLocalMinor_pos (J : Finset (Fin 3)) (hJ : 1 ∈ J)
    (u v : ℝ) {b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q)
    {E : Finset (Fin 3)} (hE : 1 ∉ E) : 0 < maskedReferenceLocalMinor J u v b q E := by
  unfold maskedReferenceLocalMinor
  apply mul_pos (Finset.prod_pos fun i _ ↦ shareRootRatio_pos u v i)
  apply add_pos_of_pos_of_nonneg
  · exact (maskedLocalShare_pos J u v hJ).trans_le
      (Finset.single_le_sum (fun j _ ↦ maskedLocalShare_nonneg J u v j) (Finset.mem_compl.mpr hE))
  · exact mul_nonneg (mul_nonneg (mul_nonneg hb hq) (maskedLocalShare_nonneg J u v 1))
      (Finset.sum_nonneg fun j _ ↦ maskedLocalShare_nonneg J u v j)

theorem maskedReferenceLocalMinor_le (J : Finset (Fin 3)) (hJ : J.Nonempty) (u v u' v' : ℝ) {b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q)
    (E : Finset (Fin 3)) :
    maskedReferenceLocalMinor J u v b q E ≤
      Real.exp (7 * (|u - u'| + |v - v'|)) * maskedReferenceLocalMinor J u' v' b q E := by
  let d := |u - u'| + |v - v'|
  have hd : 0 ≤ d := by positivity
  have hsum (s : Finset (Fin 3)) :
      (∑ j ∈ s, maskedLocalShare J u v j) ≤ Real.exp (2 * d) * (∑ j ∈ s, maskedLocalShare J u' v' j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ maskedLocalShare_le J hJ u v u' v' i
  have hsum₀ (s : Finset (Fin 3)) : 0 ≤ ∑ j ∈ s, maskedLocalShare J u v j :=
    Finset.sum_nonneg fun j _ ↦ maskedLocalShare_nonneg J u v j
  have hsum₀' (s : Finset (Fin 3)) : 0 ≤ ∑ j ∈ s, maskedLocalShare J u' v' j :=
    Finset.sum_nonneg fun j _ ↦ maskedLocalShare_nonneg J u' v' j
  have hprod : (∏ j ∈ E, shareRootRatio u v j) ≤
      Real.exp (3 * d) * ∏ j ∈ E, shareRootRatio u' v' j := by
    calc
      _ ≤ ∏ j ∈ E, Real.exp d * shareRootRatio u' v' j := Finset.prod_le_prod₀
        (fun j _ ↦ (shareRootRatio_pos u v j).le) (fun j _ ↦ shareRootRatio_le u v u' v' j)
      _ = Real.exp ((E.card : ℝ) * d) * ∏ j ∈ E, shareRootRatio u' v' j := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Real.exp_nat_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg (fun j _ ↦ (shareRootRatio_pos u' v' j).le))
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_right _ hd
        have hc : E.card ≤ 3 := (Finset.card_le_univ E).trans_eq (Fintype.card_fin 3)
        exact_mod_cast hc
  let K (x y : ℝ) := (∑ j ∈ Eᶜ, maskedLocalShare J x y j) + b * q * maskedLocalShare J x y 1 * (∑ j ∈ E, maskedLocalShare J x y j)
  have hbq : 0 ≤ b * q := mul_nonneg hb hq
  have hK : K u v ≤ Real.exp (4 * d) * K u' v' := by
    unfold K
    rw [mul_add]
    apply add_le_add
    · exact (hsum Eᶜ).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by linarith only [hd])) (hsum₀' _))
    · have h := mul_le_mul (maskedLocalShare_le J hJ u v u' v' 1) (hsum E) (hsum₀ _)
        (mul_nonneg (Real.exp_pos _).le (maskedLocalShare_nonneg J _ _ 1))
      have h' := mul_le_mul_of_nonneg_left h hbq
      rw [show 4 * d = 2 * d + 2 * d by ring, Real.exp_add]
      linarith only [h', show
        (b * q) * (maskedLocalShare J u v 1 * ∑ j ∈ E, maskedLocalShare J u v j) =
          b * q * maskedLocalShare J u v 1 * (∑ j ∈ E, maskedLocalShare J u v j) by ring,
        show (b * q) * (Real.exp (2 * d) * maskedLocalShare J u' v' 1 *
            (Real.exp (2 * d) * ∑ j ∈ E, maskedLocalShare J u' v' j)) =
          Real.exp (2 * d) * Real.exp (2 * d) *
            (b * q * maskedLocalShare J u' v' 1 * (∑ j ∈ E, maskedLocalShare J u' v' j)) by ring]
  have hK₀ : 0 ≤ K u v := add_nonneg (hsum₀ _) (mul_nonneg (mul_nonneg hbq (maskedLocalShare_nonneg J _ _ 1)) (hsum₀ _))
  change (∏ j ∈ E, shareRootRatio u v j) * K u v ≤
    Real.exp (7 * d) * ((∏ j ∈ E, shareRootRatio u' v' j) * K u' v')
  calc
    _ ≤ (Real.exp (3 * d) * ∏ j ∈ E, shareRootRatio u' v' j) * (Real.exp (4 * d) * K u' v') :=
      mul_le_mul hprod hK hK₀ (mul_nonneg (Real.exp_pos _).le
        (Finset.prod_nonneg fun j _ ↦ (shareRootRatio_pos _ _ _).le))
    _ = _ := by rw [show 7 * d = 3 * d + 4 * d by ring, Real.exp_add]; ring

end NHBandPoisson
