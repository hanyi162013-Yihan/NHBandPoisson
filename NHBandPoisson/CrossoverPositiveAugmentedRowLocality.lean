module

public import NHBandPoisson.CrossoverPhysicalAugmentedRowClip

/-! A regular augmented row only uses nearby positive increments.
This permits the inverse estimate with arbitrary positive increments
at the removed sites. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "U[" k "]" => ComplexUnitary F[k]
local notation "P[" k "]" => F[k] × F[k]
local notation "I[" k "," l "]" => (J[l] × P[k]) ⊕ (J[l] × P[k])

set_option maxHeartbeats 3500000 in
theorem ginibreRingGaugedAugmented_row_eq_of_nearby_frame_agree {l k : ℕ}
    (g h g' h' R : J[l] → M[k]) (Y : J[l] → U[k]) (a : ℂ) (i j : I[k,l])
    (hg : ∀ p : J[l], cyclicBlockDistance (ginibreRingAugmentedSite i) p ≤ 1 → g p = g' p)
    (hh : ∀ p : J[l], cyclicBlockDistance (ginibreRingAugmentedSite i) p ≤ 1 → h p = h' p) :
    ginibreRingGaugedAugmented g h R Y a i j = ginibreRingGaugedAugmented g' h' R Y a i j := by
  let p := ginibreRingAugmentedSite i
  let q := ginibreRingAugmentedSite j
  by_cases hj : cyclicBlockDistance p q ≤ 1
  · have hSelf : cyclicBlockDistance p p ≤ 1 := by rw [cyclicBlockDistance_self]; omega
    have hNext : cyclicBlockDistance p (finRotate (l+1) p) ≤ 1 := cyclicBlockDistance_finRotate_le p
    have hg₀ := hg p hSelf
    have hh₀ := hh p hSelf
    have hg₁ := hg (finRotate (l+1) p) hNext
    have hh₁ := hh (finRotate (l+1) p) hNext
    have hg₂ := hg q hj
    have hh₂ := hh q hj
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [p,q,ginibreRingAugmentedSite,Sum.elim_inl,Sum.elim_inr] at hg₀ hh₀ hg₁ hh₁ hg₂ hh₂ <;>
      simp only [ginibreRingGaugedAugmented,ginibreRingGaugedEdgeMatrix,ginibreRingLocalTheta,
        hg₀,hh₀,hg₁,hh₁,hg₂,hh₂]
  · have hFar : 1 < cyclicBlockDistance p q := lt_of_not_ge hj
    rw [ginibreBandedWithin_ringGaugedAugmented g h R Y a i j hFar,
      ginibreBandedWithin_ringGaugedAugmented g' h' R Y a i j hFar]

set_option maxHeartbeats 4300000 in
theorem exists_ginibreRingGaugedAugmented_near_on_locally_regular_rows (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ {l : ℕ} (a : ℂ), ‖a‖ ≤ 1 →
    ∀ (g h R : J[l] → M[k]) (Y : J[l] → U[k]) (i j : I[k,l]),
    let p := ginibreRingAugmentedSite i
    (∀ v, cyclicBlockDistance p v ≤ 1 → ‖g v-1‖ ≤ d ∧ ‖h v-1‖ ≤ d) →
    ‖R p-((1-‖a‖^2:ℝ):ℂ) • 1‖ ≤ d →
    (∀ v, cyclicBlockDistance p v ≤ 1 → ‖(Y p).val-(Y v).val‖ ≤ d/2) →
    ‖(ginibreRingGaugedAugmented g h R Y a - ginibreRingGaugedAugmentedFlat l (k+1) a) i j‖ ≤ ε := by
  obtain ⟨d,hd,H⟩ := exists_ginibreRingGaugedAugmented_near_on_regular_rows k hε
  refine ⟨d,hd,?_⟩
  intro l a ha g h R Y i j p hLoc hR hY
  let g' (v : J[l]) := if cyclicBlockDistance p v ≤ 1 then g v else 1
  let h' (v : J[l]) := if cyclicBlockDistance p v ≤ 1 then h v else 1
  have hg' (v : J[l]) : ‖g' v-1‖ ≤ d := by
    unfold g'
    split_ifs with hv
    · exact (hLoc v hv).1
    · simpa only [sub_self,norm_zero] using hd.le
  have hh' (v : J[l]) : ‖h' v-1‖ ≤ d := by
    unfold h'
    split_ifs with hv
    · exact (hLoc v hv).2
    · simpa only [sub_self,norm_zero] using hd.le
  have hEq := ginibreRingGaugedAugmented_row_eq_of_nearby_frame_agree g h g' h' R Y a i j
    (fun v hv => (ite_eq_left hv).symm) (fun v hv => (ite_eq_left hv).symm)
  rw [Matrix.sub_apply, hEq, ← Matrix.sub_apply]
  exact H a ha g' h' R Y hg' hh' i j hR hY

theorem exists_crossoverAugmentedReplaceRows_inverse_of_local_frame (k : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ d K : ℝ, 0 < d ∧ 1 ≤ K ∧ ∀ {l : ℕ} (a : ℂ), ‖a‖ ≤ 1 → δ ≤ 1-‖a‖^2 →
      ∀ (g h R : J[l] → M[k]) (Y : J[l] → U[k]) (D : Finset J[l]),
      (∀ p ∉ D, ∀ v, cyclicBlockDistance p v ≤ 1 → ‖g v-1‖ ≤ d ∧ ‖h v-1‖ ≤ d) →
      (∀ p ∉ D, ‖R p-((1-‖a‖^2:ℝ):ℂ) • 1‖ ≤ d) →
      (∀ p ∉ D, ∀ v, cyclicBlockDistance p v ≤ 1 → ‖(Y p).val-(Y v).val‖ ≤ d/2) →
      let A := ginibreRingGaugedAugmented g h R Y a
      let A₀ := ginibreRingGaugedAugmentedFlat l (k+1) a
      let T := crossoverAugmentedReplaceRows A A₀ D
      let dist (i j : I[k,l]) := cyclicBlockDistance (ginibreRingAugmentedSite i) (ginibreRingAugmentedSite j)
      IsUnit T.det ∧ ‖T‖ ≤ 4 ∧ ‖T⁻¹‖ ≤ 2*K ∧
        ∀ i j, ‖T⁻¹ i j‖ ≤ (1-((4*(2*K))^2)⁻¹)^((dist i j-1)/2)*(4*(2*K)^2) := by
  obtain ⟨ε,K,hε,hK,HInv⟩ := exists_crossoverAugmentedReplaceRows_inverse k hδ
  obtain ⟨d,hd,H⟩ := exists_ginibreRingGaugedAugmented_near_on_locally_regular_rows k hε
  refine ⟨d,K,hd,hK,?_⟩
  intro l a ha hδa g h R Y D hLoc hR hY A A₀ T dist
  refine HInv a hδa A D (ginibreBandedWithin_ringGaugedAugmented g h R Y a) ?_
  intro i j hi
  exact H a ha g h R Y i j (hLoc _ hi) (hR _ hi) (hY _ hi)

end NHBandPoisson
