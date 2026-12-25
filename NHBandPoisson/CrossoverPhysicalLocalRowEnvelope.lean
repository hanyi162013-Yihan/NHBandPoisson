module

public import NHBandPoisson.CrossoverPhysicalSiteRowCost

/-! The magnitude of a replaced physical row depends on its own radial
matrix and bounded local frame coefficients. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l + 1)
local notation "F[" k "]" => Fin (k + 1)
local notation "M[" k "]" => Matrix (F[k]) (F[k]) ℂ
local notation "P[" k "]" => F[k] × F[k]
local notation "I[" k "," l "]" => (J[l] × P[k]) ⊕ (J[l] × P[k])

private theorem norm_ite_zero_le (p : Prop) [Decidable p] (z : ℂ) {B : ℝ}
    (hB : 0 ≤ B) (hz : ‖z‖ ≤ B) : ‖(if p then z else 0)‖ ≤ B := by
  split_ifs
  · exact hz
  · simpa only [norm_zero] using hB

set_option maxHeartbeats 2400000 in
theorem norm_ginibreRingGaugedAugmented_entry_le_of_coefficient_bounds {l k : ℕ}
    (g h R : J[l] → M[k]) (Y : J[l] → ComplexUnitary (F[k])) (s : ℂ) (hs : ‖s‖ ≤ 1)
    {B : ℝ} (hB : 1 ≤ B)
    (hL : ∀ i a b, ‖ginibreLocalSpecialThetaLeft (g i) (h i) a b‖ ≤ B)
    (hR : ∀ i a b, ‖ginibreLocalSpecialThetaRight (g i) (h i) a b‖ ≤ B)
    (hE : ∀ i a b, ‖ginibreLocalSpecialEdgeCovariance (g i) (h i) a b‖ ≤ B)
    (i j : I[k,l]) :
    ‖ginibreRingGaugedAugmented g h R Y s i j‖ ≤ 4 * B * (1 + ‖R (ginibreRingAugmentedSite i)‖) := by
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hTheta (p q : J[l]) (a b : F[k]) : ‖ginibreRingLocalTheta g h p q a b‖ ≤ 2 * B := by
    simp only [ginibreRingLocalTheta, Matrix.add_apply, Matrix.ite_apply, Matrix.zero_apply]
    exact ((norm_add_le _ _).trans (add_le_add
      (norm_ite_zero_le _ _ hB₀ (hL p _ _))
      (norm_ite_zero_le _ _ hB₀ (hR p _ _)))).trans_eq (by ring)
  have hOne (a b : F[k]) : ‖(1 : M[k]) a b‖ ≤ 1 :=
    (norm_entry_le_ginibreL2OperatorNorm _ _ _).trans_eq norm_one
  have hUnit (p q : J[l]) (a b : F[k]) : ‖ginibreRingRelativeUnitary Y p q a b‖ ≤ 1 := by
    refine (norm_entry_le_ginibreL2OperatorNorm _ _ _).trans ?_
    unfold ginibreRingRelativeUnitary
    rw [CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_conjTranspose, CStarRing.norm_coe_unitary]
  have hEdge (p : J[l]) (a b : F[k] ⊕ F[k]) : ‖ginibreLocalSpecialEdgeCovariance (g p) (h p) a b‖ ≤ B :=
    hE p a b
  have hBig (p : J[l]) : 4 * B ≤ 4 * B * (1 + ‖R p‖) :=
    le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (norm_nonneg _))
  rcases i with i | i <;> rcases j with j | j
  · change ‖(if i.1 = j.1 ∧ i.2.1 = j.2.1 then R i.1 i.2.2 j.2.2 else 0)‖ ≤ 4 * B * (1 + ‖R i.1‖)
    refine (norm_ite_zero_le _ _ (norm_nonneg _) (norm_entry_le_ginibreL2OperatorNorm _ _ _)).trans ?_
    calc
      _ ≤ 1 + ‖R i.1‖ := le_add_of_nonneg_left zero_le_one
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith only [hB])
  · change ‖s * ginibreRingLocalTheta g h i.1 j.1 i.2.1 j.2.1 * (1 : M[k]) i.2.2 j.2.2‖ ≤ _
    rw [norm_mul, norm_mul]
    refine (mul_le_mul (mul_le_mul hs (hTheta _ _ _ _) (norm_nonneg _) zero_le_one) (hOne _ _)
      (norm_nonneg _) (by positivity)).trans ?_
    simpa only [one_mul, mul_one, ginibreRingAugmentedSite, Sum.elim_inl] using
      (show 2 * B ≤ 4 * B from by linarith).trans (hBig i.1)
  · change ‖(-star s) * star (ginibreRingLocalTheta g h j.1 i.1 j.2.1 i.2.1) *
      ginibreRingRelativeUnitary Y i.1 j.1 i.2.2 j.2.2‖ ≤ _
    rw [norm_mul, norm_mul, norm_neg, norm_star, norm_star]
    refine (mul_le_mul (mul_le_mul hs (hTheta _ _ _ _) (norm_nonneg _) zero_le_one) (hUnit _ _ _ _)
      (norm_nonneg _) (by positivity)).trans ?_
    simpa only [one_mul, mul_one, ginibreRingAugmentedSite, Sum.elim_inr] using
      (show 2 * B ≤ 4 * B from by linarith).trans (hBig i.1)
  · change ‖ginibreRingGaugedEdgeMatrix g h Y i j‖ ≤ _
    let E (p : J[l]) := ginibreLocalSpecialEdgeCovariance (g p) (h p)
    let n := finRotate (l + 1)
    let a := E (n i.1) (.inl i.2.1) (.inl j.2.1) * ginibreRingRelativeUnitary Y i.1 (n i.1) i.2.2 j.2.2
    let b := E i.1 (.inr i.2.1) (.inr j.2.1) * (1 : M[k]) i.2.2 j.2.2
    let c := E j.1 (.inl i.2.1) (.inr j.2.1) * ginibreRingRelativeUnitary Y i.1 j.1 i.2.2 j.2.2
    let d := E i.1 (.inr i.2.1) (.inl j.2.1) * (1 : M[k]) i.2.2 j.2.2
    have ha : ‖a‖ ≤ B := by unfold a E; rw [norm_mul]; exact (mul_le_mul (hEdge _ _ _) (hUnit _ _ _ _) (norm_nonneg _) hB₀).trans_eq (mul_one _)
    have hb : ‖b‖ ≤ B := by unfold b E; rw [norm_mul]; exact (mul_le_mul (hEdge _ _ _) (hOne _ _) (norm_nonneg _) hB₀).trans_eq (mul_one _)
    have hc : ‖c‖ ≤ B := by unfold c E; rw [norm_mul]; exact (mul_le_mul (hEdge _ _ _) (hUnit _ _ _ _) (norm_nonneg _) hB₀).trans_eq (mul_one _)
    have hd : ‖d‖ ≤ B := by unfold d E; rw [norm_mul]; exact (mul_le_mul (hEdge _ _ _) (hOne _ _) (norm_nonneg _) hB₀).trans_eq (mul_one _)
    change ‖(if i.1 = j.1 then a + b else 0) + (if j.1 = n i.1 then c else 0) +
      (if j.1 = n.symm i.1 then d else 0)‖ ≤ _
    refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      (norm_ite_zero_le _ _ (add_nonneg hB₀ hB₀) ((norm_add_le _ _).trans (add_le_add ha hb)))
      (norm_ite_zero_le _ _ hB₀ hc))) (norm_ite_zero_le _ _ hB₀ hd))).trans ?_
    exact (show B + B + B + B = 4 * B by ring).le.trans (hBig i.1)

private theorem norm_matrix_le_one_add_of_sub_le_one {I : Type*} [Fintype I] [DecidableEq I]
    (A A₀ : Matrix I I ℂ) (h : ‖A - A₀‖ ≤ 1) : ‖A‖ ≤ 1 + ‖A₀‖ := by
  calc
    _ = ‖A - A₀ + A₀‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left h _)

set_option maxHeartbeats 3200000 in
theorem exists_ginibreRingGaugedAugmented_sub_flat_site_entry_bound (k : ℕ) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ {l : ℕ}, ∀ (g h R : J[l] → M[k])
    (Y : J[l] → ComplexUnitary (F[k])) (s : ℂ), ‖s‖ ≤ 1 →
    (∀ i, ‖g i - 1‖ ≤ d) → (∀ i, ‖h i - 1‖ ≤ d) →
    ∀ i j : I[k,l], ‖(ginibreRingGaugedAugmented g h R Y s - ginibreRingGaugedAugmentedFlat l (k + 1) s) i j‖ ≤
      C * (1 + ‖R (ginibreRingAugmentedSite i)‖) := by
  obtain ⟨d, hd, hCoeff⟩ := exists_ginibreLocalSpecialCoefficients_near (F := F[k]) (by norm_num : (0 : ℝ) < 1)
  let B := 1 + ‖ginibreLocalSpecialThetaLeft (1 : M[k]) 1‖ +
    ‖ginibreLocalSpecialThetaRight (1 : M[k]) 1‖ + ‖ginibreLocalSpecialEdgeCovariance (1 : M[k]) 1‖
  have hB : 1 ≤ B := by
    unfold B
    linarith only [norm_nonneg (ginibreLocalSpecialThetaLeft (1 : M[k]) 1),
      norm_nonneg (ginibreLocalSpecialThetaRight (1 : M[k]) 1), norm_nonneg (ginibreLocalSpecialEdgeCovariance (1 : M[k]) 1)]
  have hC (g h : M[k]) (hg : ‖g - 1‖ ≤ d) (hh : ‖h - 1‖ ≤ d) :
      ‖ginibreLocalSpecialThetaLeft g h‖ ≤ B ∧ ‖ginibreLocalSpecialThetaRight g h‖ ≤ B ∧
        ‖ginibreLocalSpecialEdgeCovariance g h‖ ≤ B := by
    obtain ⟨hL, hR, hE⟩ := hCoeff g h hg hh
    have hL' := norm_matrix_le_one_add_of_sub_le_one
      (ginibreLocalSpecialThetaLeft g h) (ginibreLocalSpecialThetaLeft (1 : M[k]) 1) hL
    have hR' := norm_matrix_le_one_add_of_sub_le_one
      (ginibreLocalSpecialThetaRight g h) (ginibreLocalSpecialThetaRight (1 : M[k]) 1) hR
    have hE' := norm_matrix_le_one_add_of_sub_le_one
      (ginibreLocalSpecialEdgeCovariance g h) (ginibreLocalSpecialEdgeCovariance (1 : M[k]) 1) hE
    refine ⟨hL'.trans ?_, hR'.trans ?_, hE'.trans ?_⟩ <;> unfold B <;>
      linarith only [norm_nonneg (ginibreLocalSpecialThetaLeft (1 : M[k]) 1),
        norm_nonneg (ginibreLocalSpecialThetaRight (1 : M[k]) 1), norm_nonneg (ginibreLocalSpecialEdgeCovariance (1 : M[k]) 1)]
  refine ⟨d, 12 * B, hd, by positivity, ?_⟩
  intro l g h R Y s hs hg hh i j
  let R₀ : M[k] := ((1 - ‖s‖ ^ 2 : ℝ) : ℂ) • 1
  have hR₀ : ‖R₀‖ ≤ 1 := by
    have hs₀ : 0 ≤ 1 - ‖s‖ ^ 2 := sub_nonneg.mpr ((pow_le_pow_left₀ (norm_nonneg s) hs 2).trans_eq (one_pow _))
    unfold R₀
    rw [norm_smul, norm_one, Complex.norm_real, Real.norm_of_nonneg hs₀, mul_one]
    exact sub_le_self _ (sq_nonneg _)
  have hFlat := hC 1 1 (by simpa only [sub_self, norm_zero] using hd.le)
    (by simpa only [sub_self, norm_zero] using hd.le)
  have h₀ : ‖ginibreRingGaugedAugmentedFlat l (k + 1) s i j‖ ≤ 8 * B :=
    (norm_ginibreRingGaugedAugmented_entry_le_of_coefficient_bounds (fun _ => 1) (fun _ => 1)
      (fun _ => R₀) (fun _ => 1) s hs hB (fun _ a b => (norm_entry_le_ginibreL2OperatorNorm _ a b).trans hFlat.1)
      (fun _ a b => (norm_entry_le_ginibreL2OperatorNorm _ a b).trans hFlat.2.1)
      (fun _ a b => (norm_entry_le_ginibreL2OperatorNorm _ a b).trans hFlat.2.2) i j).trans
      (by nlinarith only [mul_le_mul_of_nonneg_left hR₀ (show 0 ≤ 4 * B by positivity)])
  have h₁ := norm_ginibreRingGaugedAugmented_entry_le_of_coefficient_bounds g h R Y s hs hB
    (fun i a b => (norm_entry_le_ginibreL2OperatorNorm _ a b).trans (hC _ _ (hg i) (hh i)).1)
    (fun i a b => (norm_entry_le_ginibreL2OperatorNorm _ a b).trans (hC _ _ (hg i) (hh i)).2.1)
    (fun i a b => (norm_entry_le_ginibreL2OperatorNorm _ a b).trans (hC _ _ (hg i) (hh i)).2.2) i j
  exact ((norm_sub_le _ _).trans (add_le_add h₁ h₀)).trans
    (by nlinarith only [mul_nonneg (show 0 ≤ B by positivity) (norm_nonneg (R (ginibreRingAugmentedSite i)))])

end NHBandPoisson
