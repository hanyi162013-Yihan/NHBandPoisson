module

public import NHBandPoisson.CrossoverPhysicalClippedReferenceComparison
public import NHBandPoisson.CrossoverPositiveSpecialCoefficients

/-! Repair of the angular cycle for the clipped augmented determinant
at a nonzero bulk center. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "P" => F×F
local notation "I" => (J×P)⊕(J×P)
local notation "M" => Matrix F F ℂ

set_option maxHeartbeats 2700000 in
theorem norm_ginibreRingGaugedAugmented_sub_le_of_local_relative
    (g h R S : J→M) (Y Z : J→ComplexUnitary F) (a : ℂ) (ha : ‖a‖≤1) (i j : I)
    {K r η : ℝ} (hK : 0≤K) (hr : 0≤r) (hη : 0≤η)
    (hg : ∀ v,‖g v‖≤2) (hh : ∀ v,‖h v‖≤2)
    (hCov : ∀ v,‖ginibreLocalSpecialEdgeCovariance (g v) (h v)‖≤K)
    (hR : ‖R (ginibreRingAugmentedSite i)-S (ginibreRingAugmentedSite i)‖≤r)
    (hRel : ∀ v,cyclicBlockDistance (ginibreRingAugmentedSite i) v≤1 →
      ‖ginibreRingRelativeUnitary Y (ginibreRingAugmentedSite i) v-
        ginibreRingRelativeUnitary Z (ginibreRingAugmentedSite i) v‖≤η) :
    ‖(ginibreRingGaugedAugmented g h R Y a-ginibreRingGaugedAugmented g h S Z a) i j‖≤r+(2*K+6)*η := by
  have hZero := norm_ginibreRingGaugedAugmented_sub_le_of_local_relative_at_zero
    g h R S Y Z i j hK hr hη hCov hR hRel
  have hAllow : r+2*K*η≤r+(2*K+6)*η := by nlinarith only [hη]
  rcases i with i|i <;> rcases j with j|j
  · exact hZero.trans hAllow
  · simp only [Matrix.sub_apply,ginibreRingGaugedAugmented,sub_self,norm_zero]
    positivity
  · by_cases hFar : 1<cyclicBlockDistance i.1 j.1
    · rw [Matrix.sub_apply,ginibreBandedWithin_ringGaugedAugmented g h R Y a (.inr i) (.inl j) hFar,
          ginibreBandedWithin_ringGaugedAugmented g h S Z a (.inr i) (.inl j) hFar]
      simp only [sub_self,norm_zero]
      positivity
    · let T := ginibreRingLocalTheta g h j.1 i.1
      let V := ginibreRingRelativeUnitary Y i.1 j.1-ginibreRingRelativeUnitary Z i.1 j.1
      have hT : ‖T j.2.1 i.2.1‖≤6 := by
        refine (norm_entry_le_ginibreL2OperatorNorm _ _ _).trans ?_
        unfold T ginibreRingLocalTheta
        refine (norm_add_le _ _).trans ?_
        have hL : ‖if i.1=(finRotate (l+1)).symm j.1 then ginibreLocalSpecialThetaLeft (g j.1) (h j.1) else 0‖≤2 := by
          split_ifs
          · exact (norm_ginibreLocalSpecialThetaLeft_le _ _).trans (hg _)
          · simp
        have hR₀ : ‖if i.1=j.1 then ginibreLocalSpecialThetaRight (g j.1) (h j.1) else 0‖≤4 := by
          split_ifs
          · exact (norm_ginibreLocalSpecialThetaRight_le _ _).trans
              ((pow_le_pow_left₀ (norm_nonneg _) (hh _) 2).trans_eq (by norm_num))
          · simp
        exact (add_le_add hL hR₀).trans_eq (by norm_num)
      have hV : ‖V i.2.2 j.2.2‖≤η :=
        (norm_entry_le_ginibreL2OperatorNorm _ _ _).trans (hRel j.1 (le_of_not_gt hFar))
      change ‖((-star a)*star (T j.2.1 i.2.1))*_-
        ((-star a)*star (T j.2.1 i.2.1))*_‖≤_
      rw [← mul_sub]
      change ‖(-star a)*star (T j.2.1 i.2.1)*V i.2.2 j.2.2‖≤_
      rw [norm_mul,norm_mul,norm_neg,norm_star,norm_star]
      have hB := mul_le_mul (mul_le_mul ha hT (norm_nonneg _) (by norm_num)) hV
        (norm_nonneg _) (by norm_num : (0:ℝ)≤1*6)
      exact hB.trans (by nlinarith only [hr,mul_nonneg hK hη])
  · exact hZero.trans hAllow

set_option maxHeartbeats 10000000 in
theorem exists_crossoverBulkClippedReference_det_ratio_le_repaired_of_superset (k : ℕ)
    {δ : ℝ} (hδ : 0<δ) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ {l : ℕ} (a : ℂ),δ≤1-‖a‖^2 →
      ∀ (g h R : Fin (l + 1) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
      (Y : Fin (l + 1) → ComplexUnitary (Fin (k + 1))) {r q : ℝ},
      0 ≤ r → r ≤ d → 0 ≤ q → q + Real.pi / (l + 1 : ℝ) ≤ d →
      (∀ i, ‖g i - 1‖ ≤ d) → (∀ i, ‖h i - 1‖ ≤ d) →
      ∀ (D : Finset (Fin (l + 1))),
      crossoverWishartRadiusDefectSites r R ∪ crossoverAngularRadiusDefectSites q Y ⊆ D →
      let Q (i : Fin (l+1)) := R i-(‖a‖^2:ℝ) • (1:Matrix (Fin (k+1)) (Fin (k+1)) ℂ)
      let Q' (i : Fin (l+1)) := crossoverWishartRadiusClip r R i-(‖a‖^2:ℝ) • 1
      let G₀ := ginibreRingGaugedAugmentedFlat l (k + 1) a
      let G' := crossoverAugmentedReplaceRows (ginibreRingGaugedAugmented g h Q Y a) G₀ D
      ∃ Z : Fin (l + 1) → ComplexUnitary (Fin (k + 1)),
      (∀ i j, cyclicBlockDistance i j ≤ 1 → ‖ginibreRingRelativeUnitary Z i j - 1‖ ≤ q + Real.pi / (l + 1 : ℝ)) ∧
      (∀ i j, cyclicBlockDistance i j ≤ 1 → ‖ginibreRingRelativeUnitary Y i j - 1‖ ≤ q →
        ‖ginibreRingRelativeUnitary Z i j - ginibreRingRelativeUnitary Y i j‖ ≤ Real.pi / (l + 1 : ℝ)) ∧
      let A := ginibreRingGaugedAugmented g h Q' Z a
      IsUnit A.det ∧ ‖G'.det / A.det‖ ≤ Real.exp (C * (1 + (D.card : ℝ))) := by
  obtain ⟨d₀, K, hd₀, hK, hInv⟩ := exists_ginibreRingGaugedAugmented_inverse_on_local_chart (k + 1)
    (Nat.succ_pos k) hδ
  obtain ⟨d₁, hd₁, hEntry⟩ := exists_ginibreRingGaugedAugmented_entry_near (k + 1) (Nat.succ_pos k)
    (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨d₂, hd₂, hCoeffs⟩ := exists_ginibreLocalSpecialCoefficients_near («F» := Fin (k + 1))
    (show (0 : ℝ) < 1 by norm_num)
  let d := min 1 (min d₀ (min d₁ d₂))
  let Fiber := Fin (k + 1) × Fin (k + 1)
  let B := 1 + ‖ginibreLocalSpecialEdgeCovariance (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) 1‖
  have hB : 0 < B := by unfold B; positivity
  let C₀ := (2 * K) * 3 * (Fintype.card (Fiber ⊕ Fiber) : ℝ) ^ 2
  have hC₀ : 0 < C₀ := by
    unfold C₀
    exact mul_pos (mul_pos (mul_pos two_pos (zero_lt_one.trans_le hK)) (by norm_num))
      (pow_pos (by exact_mod_cast Fintype.card_pos (α := Fiber ⊕ Fiber)) _)
  refine ⟨d, C₀ * (1 + (2*B+6)*Real.pi), lt_min zero_lt_one (lt_min hd₀ (lt_min hd₁ hd₂)), by positivity, ?_⟩
  intro l a ha g h R Y r q hr hrd hq hqd hg hh D hDefects Q Q' G₀ G'
  let Site := Fin (l + 1)
  let Index := (Site × Fiber) ⊕ (Site × Fiber)
  let η := Real.pi / (l + 1 : ℝ)
  let R' := crossoverWishartRadiusClip r R
  obtain ⟨Z, hZ, hClose⟩ := exists_crossoverUnitary_cycle_with_repaired_relative_edges Y hq
  let A := ginibreRingGaugedAugmented g h Q' Z a
  have h₀ : d≤d₀ := (min_le_right _ _).trans (min_le_left _ _)
  have h₁ : d≤d₁ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₂ : d≤d₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hOne : d≤1 := min_le_left _ _
  have ha' : ‖a‖≤1 := by nlinarith only [ha,hδ,norm_nonneg a]
  have hR (i : Site) : ‖Q' i-((1-‖a‖^2:ℝ):ℂ) • 1‖≤d := by
    rw [show Q' i-((1-‖a‖^2:ℝ):ℂ) • (1:Matrix (Fin (k+1)) (Fin (k+1)) ℂ)=R' i-1 by
      have hSmul (s : ℝ) : (s:ℂ) • (1:Matrix (Fin (k+1)) (Fin (k+1)) ℂ)=s • 1 := by
        ext j j'
        simp [Complex.real_smul]
      rw [hSmul]
      unfold Q' R'
      module]
    exact (norm_crossoverWishartRadiusClip_sub_one_le hr R i).trans hrd
  obtain ⟨hA, _, hInvA, _⟩ := hInv l a ha g h Q' Z
    (fun i => (hg i).trans h₀) (fun i => (hh i).trans h₀) (by simpa using fun i => (hR i).trans h₀)
    (fun i j hij => ((hZ i j hij).trans hqd).trans h₀)
  have hA' := hEntry l a ha' g h Q' Z
    (fun i => (hg i).trans h₁) (fun i => (hh i).trans h₁) (by simpa using fun i => (hR i).trans h₁)
    (fun i j hij => ((hZ i j hij).trans hqd).trans h₁)
  have hCov (i : Site) : ‖ginibreLocalSpecialEdgeCovariance (g i) (h i)‖ ≤ B := by
    have hNearCov := (hCoeffs (g i) (h i) ((hg i).trans h₂) ((hh i).trans h₂)).2.2
    let X := ginibreLocalSpecialEdgeCovariance (g i) (h i)
    let X₀ := ginibreLocalSpecialEdgeCovariance (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) 1
    calc
      ‖X‖ = ‖X - X₀ + X₀‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left hNearCov _)
  let w (i : Site) := if i ∈ D then (1 : ℝ) else (2*B+6)*η
  have hw (i : Site) : 0 ≤ w i := by unfold w; split_ifs <;> positivity
  have hBand : ginibreBandedWithin (fun i j : Index => cyclicBlockDistance
      (ginibreRingAugmentedSite i) (ginibreRingAugmentedSite j)) 1 (G' - A) := by
    intro i j hFar
    change (if ginibreRingAugmentedSite i ∈ D then G₀ i j else ginibreRingGaugedAugmented g h Q Y a i j) - A i j = 0
    rw [show G₀ i j = 0 from ginibreBandedWithin_ringGaugedAugmented _ _ _ _ _ i j hFar,
      ginibreBandedWithin_ringGaugedAugmented g h Q Y a i j hFar,
      show A i j = 0 from ginibreBandedWithin_ringGaugedAugmented g h Q' Z a i j hFar, ite_self, sub_self]
  have hW (i j : Index) : ‖(G' - A) i j‖ ≤ w (ginibreRingAugmentedSite i) := by
    let p := ginibreRingAugmentedSite i
    change ‖(if p ∈ D then G₀ i j else ginibreRingGaugedAugmented g h Q Y a i j) - A i j‖ ≤ w p
    by_cases hi : p ∈ D
    · rw [ite_eq_left hi, norm_sub_rev]
      exact (show ‖A i j - G₀ i j‖ ≤ 1 from hA' i j).trans_eq (ite_eq_left hi).symm
    · rw [ite_eq_right hi, show w p = (2*B+6)*η from ite_eq_right hi]
      have hp : ¬crossoverWishartRadiusDefect r R p := by
        intro hp
        exact hi (hDefects (Finset.mem_union_left _ (by simp [crossoverWishartRadiusDefectSites, hp])))
      have hRad : ‖Q p-Q' p‖≤0 := by simp [Q,Q',crossoverWishartRadiusClip,hp]
      have hU (q' : Site) (hq' : cyclicBlockDistance p q' ≤ 1) :
          ‖ginibreRingRelativeUnitary Y p q' - ginibreRingRelativeUnitary Z p q'‖ ≤ η := by
        rw [norm_sub_rev]
        apply hClose p q' hq'
        have he : ‖ginibreRingRelativeUnitary Y p q'-1‖=‖(Y p).val-(Y q').val‖ := by
          change ‖(Y p).val*(Y q').valᴴ-1‖=_
          rw [← complexUnitary_mul_conjTranspose (Y q'),← Matrix.sub_mul]
          change ‖((Y p).val-(Y q').val)*((Y q')⁻¹).val‖=_
          rw [CStarRing.norm_mul_coe_unitary]
        rw [he]
        exact le_of_not_gt fun h => hi (hDefects (Finset.mem_union_right _
          ((mem_crossoverAngularRadiusDefectSites q Y p).mpr ⟨q', hq', h⟩)))
      have hg₀ (v : Site) : ‖g v‖≤2 := by
        have h := norm_add_le (g v-1) 1
        rw [sub_add_cancel,norm_one] at h
        linarith only [h,hg v,hOne]
      have hh₀ (v : Site) : ‖h v‖≤2 := by
        have h' := norm_add_le (h v-1) 1
        rw [sub_add_cancel,norm_one] at h'
        linarith only [h',hh v,hOne]
      have hNorm := norm_ginibreRingGaugedAugmented_sub_le_of_local_relative g h Q Q' Y Z a ha' i j
        hB.le (le_refl 0) (by positivity : 0≤η) hg₀ hh₀ hCov hRad hU
      simpa only [Matrix.sub_apply, zero_add, A] using hNorm
  have hSum : ∑ i, w i ≤ (D.card : ℝ) + (2*B+6)*Real.pi := by
    calc
      _ ≤ ∑ i, ((if i ∈ D then (1 : ℝ) else 0) + (2*B+6)*η) := Finset.sum_le_sum fun i _ => by
        unfold w; split_ifs <;> linarith only [show 0 ≤ (2*B+6)*η by positivity]
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, show Finset.univ.filter (· ∈ D) = D from by ext i; simp]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_succ, nsmul_eq_mul, mul_one]
        unfold η
        field_simp
  refine ⟨Z, hZ, hClose, hA, ?_⟩
  refine (norm_det_augmented_ratio_le_exp_site_entry_sum A G' hA hInvA w hw hBand hW).trans (Real.exp_le_exp.mpr ?_)
  change C₀ * (∑ i, w i) ≤ C₀ * (1 + (2*B+6)*Real.pi) * (1 + (D.card : ℝ))
  rw [mul_assoc C₀ (1 + (2*B+6)*Real.pi) (1 + (D.card : ℝ))]
  refine mul_le_mul_of_nonneg_left (hSum.trans ?_) hC₀.le
  nlinarith only [Nat.cast_nonneg (α := ℝ) D.card, mul_nonneg (show 0 ≤ (2*B+6)*Real.pi by positivity)
    (Nat.cast_nonneg (α := ℝ) D.card)]

end NHBandPoisson
