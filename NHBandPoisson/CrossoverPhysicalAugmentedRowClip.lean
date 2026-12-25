module

public import NHBandPoisson.GinibreRingAugmentedChartInverse

/-! Replacing exceptional rows by flat rows gives a banded comparison
operator without requiring a globally clipped angular field. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l + 1)
local notation "F" => Fin (k + 1)
local notation "P" => F × F
local notation "I" => (J × P) ⊕ (J × P)
local notation "M" => Matrix I I ℂ
local notation "Site[" l "]" => Fin (l + 1)
local notation "Flavor[" k "]" => Fin (k + 1) × Fin (k + 1)
local notation "Aug[" k "," l "]" => (Site[l] × Flavor[k]) ⊕ (Site[l] × Flavor[k])

def crossoverAugmentedReplaceRows (A B : M) (D : Finset J) : M :=
  fun i j => if ginibreRingAugmentedSite i ∈ D then B i j else A i j

theorem crossoverAugmentedReplaceRows_row_support (A B : M) (D : Finset J)
    (i : I) (hi : ginibreRingAugmentedSite i ∉ D) (j : I) :
    (A - crossoverAugmentedReplaceRows A B D) i j = 0 := by
  simp only [crossoverAugmentedReplaceRows, Matrix.sub_apply, ite_eq_right hi, sub_self]

set_option maxHeartbeats 3100000 in
theorem exists_crossoverAugmentedReplaceRows_inverse (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε K : ℝ, 0 < ε ∧ 1 ≤ K ∧ ∀ {l : ℕ} (s : ℂ), δ ≤ 1 - ‖s‖ ^ 2 →
      ∀ (A : Matrix (Aug[k,l]) (Aug[k,l]) ℂ) (D : Finset (Site[l])),
      let A₀ := ginibreRingGaugedAugmentedFlat l (k + 1) s
      let dist (i j : Aug[k,l]) := cyclicBlockDistance (ginibreRingAugmentedSite i) (ginibreRingAugmentedSite j)
      ginibreBandedWithin dist 1 A →
      (∀ i j, ginibreRingAugmentedSite i ∉ D → ‖(A - A₀) i j‖ ≤ ε) →
      let T := crossoverAugmentedReplaceRows A A₀ D
      IsUnit T.det ∧ ‖T‖ ≤ 4 ∧ ‖T⁻¹‖ ≤ 2 * K ∧
      ∀ i j, ‖T⁻¹ i j‖ ≤ (1 - ((4 * (2 * K)) ^ 2)⁻¹) ^ ((dist i j - 1) / 2) * (4 * (2 * K) ^ 2) := by
  let K := max 1 ((2 + (2 / 3) * δ⁻¹) ^ 2 * (δ⁻¹ + 9 / 2))
  let c := 3 * (Fintype.card (Flavor[k] ⊕ Flavor[k]) : ℝ)
  let ε := (2 * K * (c + 1))⁻¹
  have hK : 1 ≤ K := le_max_left _ _
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hc : 0 ≤ c := by positivity
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε, K, hε, hK, ?_⟩
  intro l s hs A D A₀ dist hA hNear T
  have hA₀Band : ginibreBandedWithin dist 1 A₀ := ginibreBandedWithin_ringGaugedAugmented _ _ _ _ _
  have hTBand : ginibreBandedWithin dist 1 T := by
    intro i j hij
    change (if ginibreRingAugmentedSite i ∈ D then A₀ i j else A i j) = 0
    rw [hA₀Band i j hij, hA i j hij, ite_self]
  have hEntry (i j : Aug[k,l]) : ‖(T - A₀) i j‖ ≤ ε := by
    by_cases hi : ginibreRingAugmentedSite i ∈ D
    · simpa only [T, crossoverAugmentedReplaceRows, Matrix.sub_apply, ite_eq_left hi, sub_self, norm_zero] using hε.le
    · simpa only [T, crossoverAugmentedReplaceRows, Matrix.sub_apply, ite_eq_right hi] using hNear i j hi
  let e : Site[l] × (Flavor[k] ⊕ Flavor[k]) ≃ Aug[k,l] := Equiv.prodSumDistrib _ _ _
  have he (i : Site[l] × (Flavor[k] ⊕ Flavor[k])) : ginibreRingAugmentedSite (e i) = i.1 := by
    rcases i with ⟨i, p | p⟩ <;> rfl
  have hBand : ginibreBandedWithin (fun i j => cyclicBlockDistance i.1 j.1) 1 ((T - A₀).submatrix e e) := by
    intro i j hij
    have h : 1 < dist (e i) (e j) := by simpa only [dist, he] using hij
    change T (e i) (e j) - A₀ (e i) (e j) = 0
    rw [hTBand _ _ h, hA₀Band _ _ h, sub_zero]
  have hNorm : ‖T - A₀‖ ≤ c * ε := by
    rw [← ginibreL2OperatorNorm_submatrix_equiv (T - A₀) e]
    simpa only [c, Nat.cast_one, show (2 : ℝ) * 1 + 1 = 3 by norm_num] using
      l2_norm_ginibrePeriodicBand_le _ hBand hε.le (fun i j => hEntry (e i) (e j))
  have hPert : ‖T - A₀‖ ≤ (2 * K)⁻¹ := by
    refine hNorm.trans ?_
    change c * (2 * K * (c + 1))⁻¹ ≤ _
    rw [mul_inv]
    calc
      _ = (2 * K)⁻¹ * (c / (c + 1)) := by rw [div_eq_mul_inv]; ring
      _ ≤ (2 * K)⁻¹ * 1 := mul_le_mul_of_nonneg_left
        ((div_le_one (by positivity)).mpr (le_add_of_nonneg_right zero_le_one)) (by positivity)
      _ = _ := mul_one _
  obtain ⟨hUnit, hA₀, hA₀Inv⟩ := isUnit_det_and_l2_norm_ginibreRingGaugedAugmentedFlat (l := l) (k := k + 1) s hδ hs
  simpa only [show (3 : ℝ) + 1 = 4 by norm_num, Nat.reduceAdd, dist] using
    isUnit_det_and_norm_entry_inv_ginibrePeriodicPerturbation
      (ginibreRingAugmentedSite (l := l) (k := k + 1)) (show 0 < (1 : ℕ) by decide)
      A₀ T hUnit hTBand (by norm_num : (1 : ℝ) ≤ 3) hK hA₀ (hA₀Inv.trans (le_max_right _ _)) hPert

private theorem ginibreRingGaugedAugmented_row_eq_of_nearby_agree
    (g h R S : J → Matrix F F ℂ) (u v : J → ComplexUnitary F) (s : ℂ) (i : I)
    (hR : R (ginibreRingAugmentedSite i) = S (ginibreRingAugmentedSite i))
    (hu : ∀ j, cyclicBlockDistance (ginibreRingAugmentedSite i) j ≤ 1 → u j = v j) (j : I) :
    ginibreRingGaugedAugmented g h R u s i j = ginibreRingGaugedAugmented g h S v s i j := by
  let p := ginibreRingAugmentedSite i
  by_cases hj : cyclicBlockDistance p (ginibreRingAugmentedSite j) ≤ 1
  · have h₀ : u p = v p := hu p (by
      change cyclicBlockDistance p p ≤ 1
      rw [cyclicBlockDistance_self]
      exact Nat.zero_le _)
    have h₁ : u (finRotate (l + 1) p) = v (finRotate (l + 1) p) := hu _ (cyclicBlockDistance_finRotate_le p)
    have h₂ : u (ginibreRingAugmentedSite j) = v (ginibreRingAugmentedSite j) := hu _ hj
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [p, ginibreRingAugmentedSite, Sum.elim_inl, Sum.elim_inr] at hR h₀ h₁ h₂ <;>
      simp only [ginibreRingGaugedAugmented, ginibreRingGaugedEdgeMatrix, ginibreRingRelativeUnitary, hR, h₀, h₁, h₂]
  · have hFar : 1 < cyclicBlockDistance (ginibreRingAugmentedSite i) (ginibreRingAugmentedSite j) := lt_of_not_ge hj
    rw [ginibreBandedWithin_ringGaugedAugmented g h R u s i j hFar,
      ginibreBandedWithin_ringGaugedAugmented g h S v s i j hFar]

set_option maxHeartbeats 4400000 in
theorem exists_ginibreRingGaugedAugmented_near_on_regular_rows (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ {l : ℕ} (s : ℂ), ‖s‖ ≤ 1 →
    ∀ (g h R : Site[l] → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (u : Site[l] → ComplexUnitary (Fin (k + 1))),
    (∀ i, ‖g i - 1‖ ≤ d) → (∀ i, ‖h i - 1‖ ≤ d) → ∀ i j : Aug[k,l],
    let p := ginibreRingAugmentedSite i
    ‖R p - ((1 - ‖s‖ ^ 2 : ℝ) : ℂ) • 1‖ ≤ d →
    (∀ v, cyclicBlockDistance p v ≤ 1 → ‖(u p).val - (u v).val‖ ≤ d / 2) →
    ‖(ginibreRingGaugedAugmented g h R u s - ginibreRingGaugedAugmentedFlat l (k + 1) s) i j‖ ≤ ε := by
  obtain ⟨d, hd, hNear⟩ := exists_ginibreRingGaugedAugmented_entry_near (k + 1) (Nat.succ_pos k) hε
  refine ⟨d, hd, ?_⟩
  intro l s hs g h R u hg hh i j p hR hu
  let R₀ := ((1 - ‖s‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
  let S (v : Site[l]) := if v = p then R v else R₀
  let v (q : Site[l]) := if cyclicBlockDistance p q ≤ 1 then u q else u p
  have hS (q : Site[l]) : ‖S q - R₀‖ ≤ d := by
    unfold S
    split_ifs with he
    · simpa only [he, R₀] using hR
    · simpa only [sub_self, norm_zero] using hd.le
  have hv (q : Site[l]) : ‖(v q).val - (u p).val‖ ≤ d / 2 := by
    unfold v
    split_ifs with he
    · rw [norm_sub_rev]; exact hu q he
    · simp only [sub_self, norm_zero]; positivity
  have hRel (q q' : Site[l]) (_ : cyclicBlockDistance q q' ≤ 1) : ‖ginibreRingRelativeUnitary v q q' - 1‖ ≤ d := by
    have hEq : ginibreRingRelativeUnitary v q q' - 1 = ((v q).val - (v q').val) * ((v q')⁻¹).val := by
      rw [Matrix.sub_mul, show (v q').val * ((v q')⁻¹).val = 1 from Unitary.mul_star_self_of_mem (v q').property]
      rfl
    rw [hEq, CStarRing.norm_mul_coe_unitary]
    have hDiff : (v q).val - (v q').val =
        ((v q).val - (u p).val) - ((v q').val - (u p).val) := by abel
    calc
      _ ≤ ‖(v q).val - (u p).val‖ + ‖(v q').val - (u p).val‖ := by rw [hDiff]; exact norm_sub_le _ _
      _ ≤ _ := (add_le_add (hv q) (hv q')).trans_eq (by ring)
  have hEntry := hNear l s hs g h S v hg hh hS hRel i j
  have hSame := ginibreRingGaugedAugmented_row_eq_of_nearby_agree g h R S u v s i
    (show R p = S p by simp [S]) (fun q hq => (ite_eq_left hq).symm) j
  simpa only [Matrix.sub_apply, hSame] using hEntry

end NHBandPoisson
