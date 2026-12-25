module

public import NHBandPoisson.UnitIntervalFirstHit
public import NHBandPoisson.UnitIntervalSupremum

/-! Taking the generalized inverse of a monotone unit-interval profile
exchanges its upper and lower discrepancies from the identity. -/

@[expose] public noncomputable section

open Set

namespace NHBandPoisson

def unitIntervalGeneralizedInverse (F : unitInterval → unitInterval) (u : unitInterval) : unitInterval :=
  unitIntervalFirstOf (fun t ↦ u ≤ F t)

theorem unitIntervalGeneralizedInverse_le {F : unitInterval → unitInterval} {u t : unitInterval}
    (h : u ≤ F t) : unitIntervalGeneralizedInverse F u ≤ t :=
  unitIntervalFirstOf_le h

theorem monotone_unitIntervalGeneralizedInverse (F : unitInterval → unitInterval) :
    Monotone (unitIntervalGeneralizedInverse F) := by
  intro u v huv
  exact le_unitIntervalFirstOf fun t hv ↦ unitIntervalGeneralizedInverse_le (huv.trans hv)

theorem lt_level_of_lt_unitIntervalGeneralizedInverse {F : unitInterval → unitInterval}
    {u t : unitInterval} (h : t < unitIntervalGeneralizedInverse F u) : F t < u :=
  lt_of_not_ge fun ht ↦ h.not_ge (unitIntervalGeneralizedInverse_le ht)

private theorem exists_pred_of_unitIntervalFirstOf_lt {P : unitInterval → Prop}
    {t : unitInterval} (h : unitIntervalFirstOf P < t) :
    ∃ s : unitInterval, P s ∧ s < t := by
  change sInf (unitIntervalFirstCandidates P) < (t:ℝ) at h
  obtain ⟨_,⟨s,hs,rfl⟩,hst⟩ := (csInf_lt_iff (bddBelow_unitIntervalFirstCandidates P)
    (unitIntervalFirstCandidates_nonempty P)).mp h
  rcases hs with hs | hs
  · exact ⟨s,hs,hst⟩
  · rw [mem_singleton_iff.mp hs] at hst
    exact (hst.not_ge t.2.2).elim

theorem level_le_of_unitIntervalGeneralizedInverse_lt {F : unitInterval → unitInterval} (hF : Monotone F)
    {u t : unitInterval} (h : unitIntervalGeneralizedInverse F u < t) : u ≤ F t := by
  obtain ⟨s,hs,hst⟩ := exists_pred_of_unitIntervalFirstOf_lt h
  exact hs.trans (hF hst.le)

theorem le_unitIntervalGeneralizedInverse_of_lt_level {F : unitInterval → unitInterval} (hF : Monotone F)
    {u t : unitInterval} (h : F t < u) : t ≤ unitIntervalGeneralizedInverse F u :=
  le_of_not_gt fun ht ↦ h.not_ge (level_le_of_unitIntervalGeneralizedInverse_lt hF ht)

def unitIntervalUpperDiscrepancy (F : unitInterval → unitInterval) : ℝ :=
  sSup (range fun t : unitInterval ↦ (F t:ℝ)-(t:ℝ))

def unitIntervalLowerDiscrepancy (F : unitInterval → unitInterval) : ℝ :=
  sSup (range fun t : unitInterval ↦ (t:ℝ)-(F t:ℝ))

theorem bddAbove_range_unitIntervalUpperDiscrepancyTerms (F : unitInterval → unitInterval) :
    BddAbove (range fun t : unitInterval ↦ (F t:ℝ)-(t:ℝ)) :=
  ⟨1,by rintro _ ⟨t,rfl⟩; exact (sub_le_self _ t.2.1).trans (F t).2.2⟩

theorem bddAbove_range_unitIntervalLowerDiscrepancyTerms (F : unitInterval → unitInterval) :
    BddAbove (range fun t : unitInterval ↦ (t:ℝ)-(F t:ℝ)) :=
  ⟨1,by rintro _ ⟨t,rfl⟩; exact (sub_le_self _ (F t).2.1).trans t.2.2⟩

theorem le_unitIntervalUpperDiscrepancy (F : unitInterval → unitInterval) (t : unitInterval) :
    (F t:ℝ)-(t:ℝ) ≤ unitIntervalUpperDiscrepancy F :=
  le_csSup (bddAbove_range_unitIntervalUpperDiscrepancyTerms F) (mem_range_self t)

theorem le_unitIntervalLowerDiscrepancy (F : unitInterval → unitInterval) (t : unitInterval) :
    (t:ℝ)-(F t:ℝ) ≤ unitIntervalLowerDiscrepancy F :=
  le_csSup (bddAbove_range_unitIntervalLowerDiscrepancyTerms F) (mem_range_self t)

theorem unitIntervalUpperDiscrepancy_nonneg (F : unitInterval → unitInterval) :
    0 ≤ unitIntervalUpperDiscrepancy F := by
  have h := le_unitIntervalUpperDiscrepancy F 0
  change (F 0:ℝ)-0 ≤ _ at h
  linarith [(F 0).2.1]

theorem unitIntervalLowerDiscrepancy_nonneg (F : unitInterval → unitInterval) :
    0 ≤ unitIntervalLowerDiscrepancy F := by
  have h := le_unitIntervalLowerDiscrepancy F 1
  change 1-(F 1:ℝ) ≤ _ at h
  linarith [(F 1).2.2]

private theorem exists_unitInterval_between {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (h : a < b) :
    ∃ t : unitInterval, a < (t:ℝ) ∧ (t:ℝ) < b :=
  ⟨⟨(a+b)/2,by linarith,by linarith⟩,by dsimp; linarith,by dsimp; linarith⟩

theorem unitIntervalLowerDiscrepancy_generalizedInverse {F : unitInterval → unitInterval}
    (hF : Monotone F) :
    unitIntervalLowerDiscrepancy (unitIntervalGeneralizedInverse F) = unitIntervalUpperDiscrepancy F := by
  let Q := unitIntervalGeneralizedInverse F
  apply le_antisymm
  · apply csSup_le (range_nonempty _)
    rintro _ ⟨u,rfl⟩
    apply le_of_not_gt
    intro h
    have hU := unitIntervalUpperDiscrepancy_nonneg F
    obtain ⟨t,hQt,ht⟩ := exists_unitInterval_between (Q u).2.1
      (show (u:ℝ)-unitIntervalUpperDiscrepancy F ≤ 1 from (sub_le_self _ hU).trans u.2.2)
      (show (Q u:ℝ) < (u:ℝ)-unitIntervalUpperDiscrepancy F by linarith)
    have hAt : (u:ℝ) ≤ (F t:ℝ) := level_le_of_unitIntervalGeneralizedInverse_lt hF hQt
    linarith [le_unitIntervalUpperDiscrepancy F t]
  · apply csSup_le (range_nonempty _)
    rintro _ ⟨t,rfl⟩
    have hQt : (Q (F t):ℝ) ≤ (t:ℝ) := unitIntervalGeneralizedInverse_le le_rfl
    linarith [le_unitIntervalLowerDiscrepancy Q (F t)]

theorem unitIntervalUpperDiscrepancy_generalizedInverse {F : unitInterval → unitInterval}
    (hF : Monotone F) :
    unitIntervalUpperDiscrepancy (unitIntervalGeneralizedInverse F) = unitIntervalLowerDiscrepancy F := by
  let Q := unitIntervalGeneralizedInverse F
  apply le_antisymm
  · apply csSup_le (range_nonempty _)
    rintro _ ⟨u,rfl⟩
    apply le_of_not_gt
    intro h
    have hD := unitIntervalLowerDiscrepancy_nonneg F
    obtain ⟨t,ht,htQ⟩ := exists_unitInterval_between (add_nonneg u.2.1 hD) (Q u).2.2
      (show (u:ℝ)+unitIntervalLowerDiscrepancy F < (Q u:ℝ) by linarith)
    have hAt : (F t:ℝ) < (u:ℝ) := lt_level_of_lt_unitIntervalGeneralizedInverse htQ
    linarith [le_unitIntervalLowerDiscrepancy F t]
  · apply csSup_le (range_nonempty _)
    rintro _ ⟨t,rfl⟩
    apply le_of_not_gt
    intro h
    have hU := unitIntervalUpperDiscrepancy_nonneg Q
    obtain ⟨u,htu,hu⟩ := exists_unitInterval_between (F t).2.1
      (show (t:ℝ)-unitIntervalUpperDiscrepancy Q ≤ 1 from (sub_le_self _ hU).trans t.2.2)
      (show (F t:ℝ) < (t:ℝ)-unitIntervalUpperDiscrepancy Q by linarith)
    have htQ : (t:ℝ) ≤ (Q u:ℝ) := le_unitIntervalGeneralizedInverse_of_lt_level hF htu
    linarith [le_unitIntervalUpperDiscrepancy Q u]

theorem abs_unitIntervalGeneralizedInverse_sub_le_of_abs_sub_le {F : unitInterval → unitInterval}
    (hF : Monotone F) {d : ℝ} (h : ∀ t : unitInterval, |(F t:ℝ)-(t:ℝ)| ≤ d) (u : unitInterval) :
    |(unitIntervalGeneralizedInverse F u:ℝ)-(u:ℝ)| ≤ d := by
  have hU : unitIntervalUpperDiscrepancy F ≤ d :=
    csSup_le (range_nonempty _) (by rintro _ ⟨t,rfl⟩; exact (le_abs_self _).trans (h t))
  have hD : unitIntervalLowerDiscrepancy F ≤ d :=
    csSup_le (range_nonempty _) (by
      rintro _ ⟨t,rfl⟩
      have hh := h t
      rw [abs_sub_comm] at hh
      exact (le_abs_self _).trans hh)
  have h1 := (le_unitIntervalUpperDiscrepancy (unitIntervalGeneralizedInverse F) u).trans
    (unitIntervalUpperDiscrepancy_generalizedInverse hF ▸ hD)
  have h2 := (le_unitIntervalLowerDiscrepancy (unitIntervalGeneralizedInverse F) u).trans
    (unitIntervalLowerDiscrepancy_generalizedInverse hF ▸ hU)
  exact abs_le.mpr ⟨by linarith,h1⟩

def unitIntervalScaledDiscrepancyExtrema (c : ℝ) (F : unitInterval → unitInterval) : ℝ × ℝ :=
  (sSup (range fun t : unitInterval ↦ c*((F t:ℝ)-(t:ℝ))),
    sSup (range fun t : unitInterval ↦ -(c*((F t:ℝ)-(t:ℝ)))))

theorem unitIntervalScaledDiscrepancyExtrema_eq_smul {c : ℝ} (hc : 0 ≤ c)
    (F : unitInterval → unitInterval) :
    unitIntervalScaledDiscrepancyExtrema c F =
      c • (unitIntervalUpperDiscrepancy F,unitIntervalLowerDiscrepancy F) := by
  apply Prod.ext
  · exact (mul_csSup_range_of_nonneg hc (bddAbove_range_unitIntervalUpperDiscrepancyTerms F)).symm
  · change sSup (range fun t : unitInterval ↦ -(c*((F t:ℝ)-(t:ℝ)))) =
      c*unitIntervalLowerDiscrepancy F
    simp only [← mul_neg,neg_sub]
    exact (mul_csSup_range_of_nonneg hc (bddAbove_range_unitIntervalLowerDiscrepancyTerms F)).symm

theorem unitIntervalScaledDiscrepancyExtrema_generalizedInverse
    {F : unitInterval → unitInterval} (hF : Monotone F) {c : ℝ} (hc : 0 ≤ c) :
    unitIntervalScaledDiscrepancyExtrema c (unitIntervalGeneralizedInverse F) =
      (unitIntervalScaledDiscrepancyExtrema c F).swap := by
  rw [unitIntervalScaledDiscrepancyExtrema_eq_smul hc,unitIntervalScaledDiscrepancyExtrema_eq_smul hc F,
    unitIntervalUpperDiscrepancy_generalizedInverse hF,unitIntervalLowerDiscrepancy_generalizedInverse hF]
  rfl

end NHBandPoisson
