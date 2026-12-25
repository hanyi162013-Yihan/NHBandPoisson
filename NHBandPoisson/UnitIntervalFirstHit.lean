module

public import NHBandPoisson.DyadicPathReflection
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue

/-! The first time at a closed level is obtained by taking limits of
grid crossings, first refining the grid and then raising the level. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

def unitIntervalFirstCandidates (P : unitInterval → Prop) : Set ℝ :=
  Subtype.val '' ({t | P t} ∪ ({1} : Set unitInterval))

theorem unitIntervalFirstCandidates_nonempty (P : unitInterval → Prop) :
    (unitIntervalFirstCandidates P).Nonempty :=
  ⟨1,1,Or.inr rfl,rfl⟩

theorem bddBelow_unitIntervalFirstCandidates (P : unitInterval → Prop) :
    BddBelow (unitIntervalFirstCandidates P) := by
  refine ⟨0,?_⟩
  rintro _ ⟨t,_,rfl⟩
  exact t.2.1

def unitIntervalFirstOf (P : unitInterval → Prop) : unitInterval :=
  ⟨sInf (unitIntervalFirstCandidates P),
    le_csInf (unitIntervalFirstCandidates_nonempty P) (by
      intro x hx
      rcases hx with ⟨t,_,he⟩
      rw [← he]
      exact t.2.1),
    csInf_le (bddBelow_unitIntervalFirstCandidates P)
      (show (1:ℝ) ∈ unitIntervalFirstCandidates P from ⟨(1:unitInterval),Or.inr rfl,rfl⟩)⟩

theorem unitIntervalFirstOf_le {P : unitInterval → Prop} {t : unitInterval} (ht : P t) :
    unitIntervalFirstOf P ≤ t :=
  csInf_le (bddBelow_unitIntervalFirstCandidates P) ⟨t,Or.inl ht,rfl⟩

theorem le_unitIntervalFirstOf {P : unitInterval → Prop} {t : unitInterval}
    (ht : ∀ s, P s → t ≤ s) : t ≤ unitIntervalFirstOf P := by
  apply le_csInf (unitIntervalFirstCandidates_nonempty P)
  rintro _ ⟨s,hs,rfl⟩
  rcases hs with hs | hs
  · exact ht s hs
  · rw [mem_singleton_iff.mp hs]
    exact t.2.2

theorem unitIntervalFirstOf_mem_or_eq_one {P : unitInterval → Prop} (h : IsClosed {t | P t}) :
    P (unitIntervalFirstOf P) ∨ unitIntervalFirstOf P = 1 := by
  have hC : IsCompact (unitIntervalFirstCandidates P) :=
    ((h.union isClosed_singleton).isCompact).image continuous_subtype_val
  obtain ⟨t,ht,he⟩ := hC.sInf_mem (unitIntervalFirstCandidates_nonempty P)
  have ht' : t = unitIntervalFirstOf P := Subtype.ext he
  simpa only [ht',mem_union,mem_ofPred_eq,mem_singleton_iff] using ht

def unitIntervalFirstAbove (a : ℝ) (f : C(unitInterval, ℝ)) : unitInterval :=
  unitIntervalFirstOf (fun t ↦ a < f t)

def unitIntervalFirstHit (a : ℝ) (f : C(unitInterval, ℝ)) : unitInterval :=
  unitIntervalFirstOf (fun t ↦ a ≤ f t)

theorem unitIntervalFirstHit_le {a : ℝ} {f : C(unitInterval, ℝ)} {t : unitInterval}
    (h : a ≤ f t) : unitIntervalFirstHit a f ≤ t := unitIntervalFirstOf_le h

theorem lt_level_of_lt_unitIntervalFirstHit {a : ℝ} {f : C(unitInterval, ℝ)} {t : unitInterval}
    (h : t < unitIntervalFirstHit a f) : f t < a :=
  lt_of_not_ge fun ht ↦ h.not_ge (unitIntervalFirstHit_le ht)

theorem unitIntervalFirstHit_mem_or_eq_one (a : ℝ) (f : C(unitInterval, ℝ)) :
    a ≤ f (unitIntervalFirstHit a f) ∨ unitIntervalFirstHit a f = 1 :=
  unitIntervalFirstOf_mem_or_eq_one (isClosed_le continuous_const f.continuous)

theorem unitIntervalFirstHit_value {a : ℝ} {f : C(unitInterval, ℝ)}
    (hStart : f 0 ≤ a) (hHit : ∃ t, a ≤ f t) :
    f (unitIntervalFirstHit a f) = a := by
  let T := unitIntervalFirstHit a f
  have hT : a ≤ f T := by
    rcases unitIntervalFirstHit_mem_or_eq_one a f with h | h
    · exact h
    · obtain ⟨t,ht⟩ := hHit
      have ht' : t = T := le_antisymm (by rw [show T = 1 from h]; exact t.2.2) (unitIntervalFirstHit_le ht)
      rwa [← ht']
  have hIV := intermediate_value_Icc (show (0:unitInterval) ≤ T from T.2.1) f.continuous.continuousOn
  obtain ⟨t,ht,hft⟩ := hIV ⟨hStart,hT⟩
  have ht' : t = T := le_antisymm ht.2 (unitIntervalFirstHit_le hft.ge)
  change f T = a
  rwa [← ht']

theorem unitDyadicFirstAbove_le_of_lt (m : ℕ) {a : ℝ} {f : C(unitInterval, ℝ)}
    {j : Fin (2^m+1)} (h : a < f (unitDyadicGrid m j)) :
    unitDyadicFirstAbove m a f ≤ unitDyadicGrid m j :=
  monotone_unitDyadicGrid m (firstAboveIndex_le_of_lt h)

theorem unitIntervalFirstAbove_le_unitDyadicFirstAbove (m : ℕ) (a : ℝ) (f : C(unitInterval, ℝ)) :
    unitIntervalFirstAbove a f ≤ unitDyadicFirstAbove m a f := by
  let j := firstAboveIndex a (unitDyadicPathEval m f)
  rcases (firstAboveIndex_eq_iff a (unitDyadicPathEval m f) j).mp rfl |>.1 with hj | hj
  · change unitIntervalFirstAbove a f ≤ unitDyadicGrid m j
    rw [hj,unitDyadicGrid_last]
    exact (unitIntervalFirstAbove a f).2.2
  · exact unitIntervalFirstOf_le hj

theorem tendsto_unitDyadicFirstAbove (a : ℝ) (f : C(unitInterval, ℝ)) :
    Tendsto (fun m ↦ unitDyadicFirstAbove m a f) atTop (𝓝 (unitIntervalFirstAbove a f)) := by
  apply tendsto_subtype_rng.mpr
  refine tendsto_order.mpr ⟨fun b hb ↦ Eventually.of_forall fun m ↦
    hb.trans_le (unitIntervalFirstAbove_le_unitDyadicFirstAbove m a f),fun b hb ↦ ?_⟩
  have h := (csInf_lt_iff (bddBelow_unitIntervalFirstCandidates (fun t ↦ a < f t))
    (unitIntervalFirstCandidates_nonempty (fun t ↦ a < f t))).mp hb
  obtain ⟨_,⟨t,ht,rfl⟩,hb'⟩ := h
  rcases ht with ht | ht
  · have hEventually : ∀ᶠ m in atTop, a < f (unitDyadicLower m t) :=
      ((f.continuous.tendsto t).comp (tendsto_unitDyadicLower t)).eventually (lt_mem_nhds ht)
    exact hEventually.mono fun m hm ↦
      (show (unitDyadicFirstAbove m a f:ℝ) ≤ (t:ℝ) from
        (unitDyadicFirstAbove_le_of_lt m (j:=unitDyadicIndex m t) hm).trans (unitDyadicLower_le m t)).trans_lt hb'
  · have hbOne : (1:ℝ) < b := by rwa [mem_singleton_iff.mp ht] at hb'
    exact Eventually.of_forall fun m ↦ (unitDyadicFirstAbove m a f).2.2.trans_lt hbOne

theorem tendsto_unitIntervalFirstAbove_of_tendsto_level
    {A : ℕ → ℝ} {a : ℝ} (hA : Tendsto A atTop (𝓝 a)) (hBelow : ∀ n, A n < a)
    (f : C(unitInterval, ℝ)) :
    Tendsto (fun n ↦ unitIntervalFirstAbove (A n) f) atTop (𝓝 (unitIntervalFirstHit a f)) := by
  let T := unitIntervalFirstHit a f
  have hUpper (n : ℕ) : unitIntervalFirstAbove (A n) f ≤ T := by
    rcases unitIntervalFirstHit_mem_or_eq_one a f with h | h
    · exact unitIntervalFirstOf_le ((hBelow n).trans_le h)
    · rw [show T = 1 from h]
      exact (unitIntervalFirstAbove (A n) f).2.2
  apply tendsto_subtype_rng.mpr
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_,fun b hb ↦ Eventually.of_forall fun n ↦
    (show (unitIntervalFirstAbove (A n) f:ℝ) ≤ (T:ℝ) from hUpper n).trans_lt hb⟩
  by_cases hB : b < 0
  · exact Eventually.of_forall fun n ↦ hB.trans_le (unitIntervalFirstAbove (A n) f).2.1
  let u : unitInterval := ⟨(b+(T:ℝ))/2,by linarith [T.2.1],by linarith [T.2.2]⟩
  have huT : u < T := by change (b+(T:ℝ))/2 < (T:ℝ); linarith
  have hbu : b < (u:ℝ) := by change b < (b+(T:ℝ))/2; linarith
  have hK : IsCompact (Iic u) := isClosed_Iic.isCompact
  obtain ⟨s,hs,hMax⟩ := hK.exists_isMaxOn ⟨u,le_rfl⟩ f.continuous.continuousOn
  have hsA : f s < a := lt_level_of_lt_unitIntervalFirstHit (hs.trans_lt huT)
  filter_upwards [hA.eventually (lt_mem_nhds hsA)] with n hn
  refine hbu.trans_le (le_unitIntervalFirstOf fun t ht ↦ le_of_not_gt fun htu ↦ ?_)
  exact ht.not_ge ((hMax htu.le).trans hn.le)

end NHBandPoisson
