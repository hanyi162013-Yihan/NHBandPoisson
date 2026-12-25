module

public import NHBandPoisson.ExpandedPartitionMarksFar
public import NHBandPoisson.PoissonPrefactorBound

/-! Section 7.3, Step 5. An estimate uniform over all leaves, both
choices of mark scale, and all disks contained in a fixed bulk. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem expandedPartitionRim_card_le (W L l : ℕ) :
    (expandedPartitionCore W L l)ᶜ.card≤6*expandedPartitionDepth W L*W := by
  let d := expandedPartitionDepth W L
  let S := (expandedPartitionCore W L l)ᶜ
  have hS (i : S) : i.val.1.val<3*d ∨ l ≤ i.val.1.val+3*d := by
    have h := i.property
    simp only [S,expandedPartitionCore,Finset.mem_compl,Finset.mem_filter,Finset.mem_univ,true_and] at h
    unfold d
    omega
  let f (i : S) : Fin (6*d) × Fin W :=
    (⟨if i.val.1.val<3*d then i.val.1.val else 3*d+(l-1-i.val.1.val),
      by have := hS i; split_ifs <;> omega⟩, i.val.2)
  have hf : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      have h := congrArg (fun p : Fin (6*d) × Fin W ↦ p.1.val) he
      simp only [f] at h
      split_ifs at h <;> omega
    · exact congrArg (fun p : Fin (6*d) × Fin W ↦ p.2) he
  have h := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] using h

theorem expandedPartitionRim_card_fraction {W L : ℕ} (hw : 1 ≤ W)
    {P : OpenPathPartition L} (hp : ExpandedBalancedPartition W L P)
    {κ : ℝ} (hκ : 24 / Real.sqrt (expandedPartitionScale W L) ≤ κ) (j : P.Leaf) :
    ((expandedPartitionCore W L (P.leafLength j))ᶜ.card:ℝ) ≤ κ*((W*P.leafLength j:ℕ):ℝ) := by
  have hl : 0 < P.leafLength j :=
    hw.trans (hp.spans.trans (P.leafLength_ge_of_minimumLength hp.min j))
  have h := (div_le_iff₀ (Nat.cast_pos.mpr hl)).mp ((hp.rim j).trans hκ)
  refine (Nat.cast_le.mpr (expandedPartitionRim_card_le W L (P.leafLength j))).trans ?_
  push_cast
  exact (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg W)).trans_eq (by ring)

set_option maxHeartbeats 1800000 in
/-- A single choice of thresholds works simultaneously for every admissible
width and length. The short-path bound only enters when the aspect ratio
satisfies (6.3). -/
theorem expanded_partition_bad_marks_disk {δ E : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (hE : 0 < E) :
    ∃ c > 0, ∃ M : ℕ, ∃ κ > 0, ∀ W L : ℕ, 1 ≤ W → 1 ≤ L → ∀ P : OpenPathPartition L,
      ExpandedBalancedPartition W L P → M * W ≤ expandedPartitionBlocks W L →
      24 / Real.sqrt (expandedPartitionScale W L) ≤ κ →
      ∀ (z : ℂ) (t R : ℝ), 0 < t → 0 < R → ball z (R/t) ⊆ bulk δ →
      (∫⁻ X, poissonBadLoss (P.unfoldedRingLeafEigenvalues t z X) R
        (poissonCutGood P (fun j ↦ expandedPartitionCore W L (P.leafLength j)) X
          (expandedPartitionThreshold W L c)) ∂matrixLaw W L) ≤
        ENNReal.ofReal (E*((W*L:ℕ):ℝ)) * volume (ball z (R/t)) := by
  obtain ⟨C,hC,_,_,M,_,hInv,_⟩ := exists_secondInverseMarkBounds hδ hδ'
  obtain ⟨A,hA,κ,hκ,η,hη,hCoeff⟩ := exists_poisson_mark_thresholds hE hC
  obtain ⟨b,hb,W₀,hTail⟩ := poisson_lemma7_1.2 δ hδ hδ' η hη
  let c := min A (min b (Real.sqrt (η*Real.pi)))
  have hc : 0 < c := lt_min hA (lt_min hb (by positivity))
  have hcA : c ≤ A := min_le_left _ _
  have hcb : c ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hcη : c^2 / Real.pi ≤ η := by
    rw [div_le_iff₀ Real.pi_pos, ← Real.le_sqrt hc.le (by positivity)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c,hc,max M W₀,κ,hκ,?_⟩
  intro W L hw hl P hp hk hrim z t R ht hR hball
  let core (j : P.Leaf) := expandedPartitionCore W L (P.leafLength j)
  let d := expandedPartitionThreshold W L c
  have hd : min A d = d := by
    apply min_eq_right
    unfold d expandedPartitionThreshold
    split
    · exact hcA
    · exact (div_le_self hc.le (by exact_mod_cast hw : (1:ℝ) ≤ W)).trans hcA
  rw [← show min A d = expandedPartitionThreshold W L c from hd]
  refine (lintegral_poissonCut_bad_le P core hw hA ht z R).trans ?_
  rw [← poisson_mark_cost_sum P _ _ hE.le]
  apply Finset.sum_le_sum
  intro j _
  have hj := P.leafLength_ge_of_minimumLength hp.min j
  have hn := hp.spans.trans hj
  have hM : M ≤ P.leafLength j :=
    (le_max_left M W₀).trans ((Nat.le_mul_of_pos_right _ hw).trans (hk.trans hj))
  have hTailj : (∫⁻ p in openSpectralDiskEvent z (R/t), poissonDerivativeShare p d
      ∂openSpectralCountingLaw W (P.leafLength j)) ≤
      ENNReal.ofReal (η*((W*P.leafLength j:ℕ):ℝ)) * volume (ball z (R/t)) := by
    unfold d expandedPartitionThreshold
    split_ifs with h
    · have hNear := expandedPartitionScale_near hw hl h
      have hB := hp.large
      rw [hNear] at hB
      have hBlocks : expandedPartitionBlocks W L = poissonNearBlocks W L := by
        rw [expandedPartitionBlocks, hNear, poissonNearBlocks]
      have hUpper : P.leafLength j ≤ W^2 :=
        (hp.max j).le.trans (by rw [hBlocks]; exact (poissonNearBlocks_bounds hw hB h).2.2.2)
      have hW₀ : W₀ ≤ W := (le_max_right M W₀).trans
        (le_of_mul_le_mul_right ((hk.trans hj).trans (hUpper.trans_eq (sq W))) (show 0 < W from hw))
      exact (lintegral_mono fun p ↦ poissonDerivativeShare_mono p hcb).trans
        (hTail _ _ hW₀ hw hn hUpper z _ (div_pos hR ht) hball)
    · exact (expanded_partition_derivative_disk_far hw _ z (R/t) c).trans
        (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right hcη (Nat.cast_nonneg _))) bot_le)
  refine (lintegral_poissonMarkDiskCost_le (core j) hA hC hκ.le hη.le hInv
    hw (hw.trans hn) hM hball (expandedPartitionRim_card_fraction hw hp hrim j) hTailj).trans ?_
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hCoeff (Nat.cast_nonneg _))) bot_le

end NHBandPoisson

