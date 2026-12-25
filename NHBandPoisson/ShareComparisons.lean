module

public import NHBandPoisson.Energy

/-! Bounds on how local shares and the reference minor factor change with the increments. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

/-- Unnormalized shares in the previous, current, and following blocks. -/
noncomputable def shareNumerator (u v : ℝ) (j : Fin 3) : ℝ :=
  if j = 0 then Real.exp (-u) else if j = 1 then 1 else Real.exp v

/-- Neighborhood shares expressed in the two incident increments. -/
noncomputable def localShare (u v : ℝ) (j : Fin 3) : ℝ :=
  shareNumerator u v j / ∑ i : Fin 3, shareNumerator u v i

theorem shareNumerator_pos (u v : ℝ) (j : Fin 3) : 0 < shareNumerator u v j := by
  unfold shareNumerator
  split_ifs <;> positivity

theorem localShare_pos (u v : ℝ) (j : Fin 3) : 0 < localShare u v j :=
  div_pos (shareNumerator_pos u v j)
    (Finset.sum_pos (fun i _ ↦ shareNumerator_pos u v i) Finset.univ_nonempty)

theorem sum_localShare (u v : ℝ) : ∑ j : Fin 3, localShare u v j = 1 := by
  unfold localShare
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, mul_inv_cancel₀]
  exact (Finset.sum_pos (fun i _ ↦ shareNumerator_pos u v i) Finset.univ_nonempty).ne'

theorem shareNumerator_le (u v u' v' : ℝ) (j : Fin 3) :
    shareNumerator u v j ≤ Real.exp (|u - u'| + |v - v'|) * shareNumerator u' v' j := by
  let d := |u - u'| + |v - v'|
  have hd : 0 ≤ d := by positivity
  have hu : -u ≤ d + (-u') := by
    dsimp only [d]
    linarith only [neg_le_abs (u - u'), abs_nonneg (v - v')]
  have hv : v ≤ d + v' := by
    dsimp only [d]
    linarith only [le_abs_self (v - v'), abs_nonneg (u - u')]
  unfold shareNumerator
  split_ifs
  · rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hu
  · rw [mul_one]
    exact Real.one_le_exp_iff.mpr hd
  · rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hv

theorem localShare_le (u v u' v' : ℝ) (j : Fin 3) :
    localShare u v j ≤ Real.exp (2 * (|u - u'| + |v - v'|)) * localShare u' v' j := by
  let d := |u - u'| + |v - v'|
  let D := ∑ i : Fin 3, shareNumerator u v i
  let D' := ∑ i : Fin 3, shareNumerator u' v' i
  have hD : 0 < D := Finset.sum_pos (fun i _ ↦ shareNumerator_pos u v i) Finset.univ_nonempty
  have hD' : 0 < D' := Finset.sum_pos (fun i _ ↦ shareNumerator_pos u' v' i) Finset.univ_nonempty
  have hden : D' ≤ Real.exp d * D := by
    change ∑ _, _ ≤ _
    unfold D
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simpa only [d, abs_sub_comm u' u, abs_sub_comm v' v] using shareNumerator_le u' v' u v i
  change shareNumerator u v j / D ≤ Real.exp (2 * d) * (shareNumerator u' v' j / D')
  rw [← mul_div_assoc, div_le_div_iff₀ hD hD']
  have hnum : shareNumerator u v j ≤ Real.exp d * shareNumerator u' v' j :=
    shareNumerator_le u v u' v' j
  calc
    _ ≤ (Real.exp d * shareNumerator u' v' j) * (Real.exp d * D) :=
      mul_le_mul hnum hden hD'.le (mul_nonneg (Real.exp_pos _).le (shareNumerator_pos _ _ _).le)
    _ = _ := by
      have he : Real.exp (2 * d) = Real.exp d * Real.exp d := by rw [two_mul, Real.exp_add]
      rw [he]
      ring

/-- The square root of the mass ratio associated with an outward column. -/
noncomputable def shareRootRatio (u v : ℝ) (j : Fin 3) : ℝ :=
  if j = 0 then Real.exp (-u / 2) else if j = 1 then 1 else Real.exp (v / 2)

theorem shareRootRatio_pos (u v : ℝ) (j : Fin 3) : 0 < shareRootRatio u v j := by
  unfold shareRootRatio
  split_ifs <;> positivity

theorem shareRootRatio_le (u v u' v' : ℝ) (j : Fin 3) :
    shareRootRatio u v j ≤ Real.exp (|u - u'| + |v - v'|) * shareRootRatio u' v' j := by
  let d := |u - u'| + |v - v'|
  have hd : 0 ≤ d := by positivity
  unfold shareRootRatio
  split_ifs
  · rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change -u / 2 ≤ d + -u' / 2
    dsimp only [d]
    linarith only [neg_le_abs (u - u'), abs_nonneg (u - u'), abs_nonneg (v - v')]
  · rw [mul_one]
    exact Real.one_le_exp_iff.mpr hd
  · rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change v / 2 ≤ d + v' / 2
    dsimp only [d]
    linarith only [le_abs_self (v - v'), abs_nonneg (u - u'), abs_nonneg (v - v')]

/-- The positive local factor in Appendix C.4. Here b is the mass-independent
spectral coefficient before multiplying by the own-block share. -/
noncomputable def referenceLocalMinor (u v b q : ℝ) (E : Finset (Fin 3)) : ℝ :=
  (∏ j ∈ E, shareRootRatio u v j) *
    ((∑ j ∈ Eᶜ, localShare u v j) + b * q * localShare u v 1 * (∑ j ∈ E, localShare u v j))

theorem referenceLocalMinor_pos (u v : ℝ) {b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q)
    {E : Finset (Fin 3)} (hE : 1 ∉ E) :
    0 < referenceLocalMinor u v b q E := by
  unfold referenceLocalMinor
  apply mul_pos (Finset.prod_pos fun i _ ↦ shareRootRatio_pos u v i)
  apply add_pos_of_pos_of_nonneg
  · exact Finset.sum_pos (fun j _ ↦ localShare_pos u v j) ⟨1, Finset.mem_compl.mpr hE⟩
  · exact mul_nonneg (mul_nonneg (mul_nonneg hb hq) (localShare_pos u v 1).le)
      (Finset.sum_nonneg fun j _ ↦ (localShare_pos u v j).le)

theorem referenceLocalMinor_le (u v u' v' : ℝ) {b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q)
    (E : Finset (Fin 3)) :
    referenceLocalMinor u v b q E ≤
      Real.exp (7 * (|u - u'| + |v - v'|)) * referenceLocalMinor u' v' b q E := by
  let d := |u - u'| + |v - v'|
  have hd : 0 ≤ d := by positivity
  have hsum (s : Finset (Fin 3)) :
      (∑ j ∈ s, localShare u v j) ≤ Real.exp (2 * d) * (∑ j ∈ s, localShare u' v' j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ localShare_le u v u' v' i
  have hsum₀ (s : Finset (Fin 3)) : 0 ≤ ∑ j ∈ s, localShare u v j :=
    Finset.sum_nonneg fun j _ ↦ (localShare_pos u v j).le
  have hsum₀' (s : Finset (Fin 3)) : 0 ≤ ∑ j ∈ s, localShare u' v' j :=
    Finset.sum_nonneg fun j _ ↦ (localShare_pos u' v' j).le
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
  let K (x y : ℝ) := (∑ j ∈ Eᶜ, localShare x y j) + b * q * localShare x y 1 * (∑ j ∈ E, localShare x y j)
  have hbq : 0 ≤ b * q := mul_nonneg hb hq
  have hK : K u v ≤ Real.exp (4 * d) * K u' v' := by
    unfold K
    rw [mul_add]
    apply add_le_add
    · exact (hsum Eᶜ).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by linarith only [hd])) (hsum₀' _))
    · have h := mul_le_mul (localShare_le u v u' v' 1) (hsum E) (hsum₀ _)
        (mul_nonneg (Real.exp_pos _).le (localShare_pos _ _ _).le)
      have h' := mul_le_mul_of_nonneg_left h hbq
      rw [show 4 * d = 2 * d + 2 * d by ring, Real.exp_add]
      linarith only [h', show
        (b * q) * (localShare u v 1 * ∑ j ∈ E, localShare u v j) =
          b * q * localShare u v 1 * (∑ j ∈ E, localShare u v j) by ring,
        show (b * q) * (Real.exp (2 * d) * localShare u' v' 1 *
            (Real.exp (2 * d) * ∑ j ∈ E, localShare u' v' j)) =
          Real.exp (2 * d) * Real.exp (2 * d) *
            (b * q * localShare u' v' 1 * (∑ j ∈ E, localShare u' v' j)) by ring]
  have hK₀ : 0 ≤ K u v := add_nonneg (hsum₀ _) (mul_nonneg (mul_nonneg hbq (localShare_pos _ _ _).le) (hsum₀ _))
  change (∏ j ∈ E, shareRootRatio u v j) * K u v ≤
    Real.exp (7 * d) * ((∏ j ∈ E, shareRootRatio u' v' j) * K u' v')
  calc
    _ ≤ (Real.exp (3 * d) * ∏ j ∈ E, shareRootRatio u' v' j) * (Real.exp (4 * d) * K u' v') :=
      mul_le_mul hprod hK hK₀ (mul_nonneg (Real.exp_pos _).le
        (Finset.prod_nonneg fun j _ ↦ (shareRootRatio_pos _ _ _).le))
    _ = _ := by rw [show 7 * d = 3 * d + 4 * d by ring, Real.exp_add]; ring

end NHBandPoisson
