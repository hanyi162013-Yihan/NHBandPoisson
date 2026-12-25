module

public import NHBandPoisson.UnitIntervalAlternatingHits

/-! A reflection removes the first crossing and moves the center of
the remaining alternating crossings by twice the level half-width. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

theorem unitIntervalAlternatingHitsFrom_reflect_firstHit
    {a c : ℝ} {f : C(unitInterval, ℝ)} (hStart : f 0 ≤ c+a) (hHit : ∃ t, c+a ≤ f t)
    (n : ℕ) (up : Bool) {s : unitInterval} (hs : unitIntervalFirstHit (c+a) f ≤ s) :
    unitIntervalAlternatingHitsFrom a c f n up s ↔
      unitIntervalAlternatingHitsFrom a (c+2*a) (unitIntervalReflectFirstHit (c+a) f) n (!up) s := by
  induction n generalizing up s with
  | zero => rfl
  | succ n ih =>
    simp only [unitIntervalAlternatingHitsFrom]
    apply exists_congr
    intro t
    apply and_congr_right
    intro ht
    have hAfter := hs.trans ht
    rw [unitIntervalReflectFirstHit_apply_after hStart hHit hAfter]
    have hOffset : signedLevelOffset (c+2*a) (!up) (2*(c+a)-f t) = signedLevelOffset c up (f t) := by
      cases up <;> simp [signedLevelOffset] <;> ring
    rw [hOffset]
    exact and_congr_right fun _ ↦ by simpa only [Bool.not_not] using ih (!up) hAfter

def unitIntervalEndpointBand (c ε : ℝ) : Set C(unitInterval, ℝ) :=
  {f | |f 1-c| < ε}

theorem measurableSet_unitIntervalEndpointBand (c ε : ℝ) :
    MeasurableSet (unitIntervalEndpointBand c ε) :=
  measurableSet_lt (continuous_abs.measurable.comp
    ((ContinuousMap.measurable_eval (1:unitInterval)).sub measurable_const)) measurable_const

theorem unitIntervalAlternatingHitSet_mem_inter_endpointBand_iff_reflect_offset
    {a c d ε : ℝ} (ha : 0 < a) (hε : ε ≤ a-|d|)
    (n : ℕ) {f : C(unitInterval, ℝ)} (hStart : f 0 ≤ c+a) :
    f ∈ unitIntervalAlternatingHitSet a c (n+1) true ∩ unitIntervalEndpointBand (c+d) ε ↔
      unitIntervalReflectFirstHit (c+a) f ∈
        unitIntervalAlternatingHitSet a (c+2*a) n true ∩ unitIntervalEndpointBand (c+2*a-d) ε := by
  let T := unitIntervalFirstHit (c+a) f
  let g := unitIntervalReflectFirstHit (c+a) f
  change (unitIntervalAlternatingHitsFrom a c f (n+1) true 0 ∧ |f 1-(c+d)| < ε) ↔
    (unitIntervalAlternatingHitsFrom a (c+2*a) g n true 0 ∧ |g 1-(c+2*a-d)| < ε)
  have hBand (hHit : ∃ t, c+a ≤ f t) : |g 1-(c+2*a-d)| = |f 1-(c+d)| := by
    have h := unitIntervalReflectFirstHit_apply_after hStart hHit (show T ≤ 1 from T.2.2)
    change g 1 = _ at h
    rw [h,show 2*(c+a)-f 1-(c+2*a-d) = -(f 1-(c+d)) by ring,abs_neg]
  have hExact (hHit : ∃ t, c+a ≤ f t) : f T = c+a := unitIntervalFirstHit_value hStart hHit
  have hLevel {d x : ℝ} : a ≤ signedLevelOffset d true x ↔ d+a ≤ x := by
    simp only [signedLevelOffset,ite_true]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨⟨t,_,ht,hTail⟩,hB⟩
    have hHit : ∃ t, c+a ≤ f t := ⟨t,hLevel.mp ht⟩
    have hT : T ≤ t := unitIntervalFirstHit_le (hLevel.mp ht)
    have hTail' := unitIntervalAlternatingHitsFrom_mono_time hT hTail
    have hAlt := (unitIntervalAlternatingHitsFrom_reflect_firstHit hStart hHit n false (s:=T) le_rfl).mp hTail'
    exact ⟨unitIntervalAlternatingHitsFrom_mono_time T.2.1 hAlt,by rwa [hBand hHit]⟩
  · rintro ⟨hAlt,hB⟩
    have hGHit : ∃ t, c+a ≤ g t := by
      cases n with
      | zero => exact ⟨1,by have h := (abs_lt.mp hB).1; linarith [le_abs_self d]⟩
      | succ n =>
        obtain ⟨t,_,ht,_⟩ := hAlt
        exact ⟨t,by have h := hLevel.mp ht; linarith⟩
    have hHit : ∃ t, c+a ≤ f t := by
      by_contra! hn
      have hg : g = f := unitIntervalReflectFirstHit_eq_self_of_no_hit hn
      exact (not_exists_of_forall_not fun t ↦ (hn t).not_ge) (hg ▸ hGHit)
    have hAfter : unitIntervalAlternatingHitsFrom a (c+2*a) g n true T := by
      cases n with
      | zero => trivial
      | succ n =>
        obtain ⟨t,_,ht,hRest⟩ := hAlt
        have ht' : c+a ≤ g t := by have h := hLevel.mp ht; linarith
        have htT : T ≤ t := by
          rw [show T = unitIntervalFirstHit (c+a) g from (unitIntervalReflectFirstHit_firstHit _ _).symm]
          exact unitIntervalFirstHit_le ht'
        exact ⟨t,htT,ht,hRest⟩
    have hTail := (unitIntervalAlternatingHitsFrom_reflect_firstHit hStart hHit n false (s:=T) le_rfl).mpr hAfter
    refine ⟨⟨T,T.2.1,hLevel.mpr (hExact hHit).ge,hTail⟩,?_⟩
    rwa [hBand hHit] at hB

theorem unitIntervalAlternatingHitSet_mem_inter_endpointBand_iff_reflect
    {a c ε : ℝ} (ha : 0 < a) (hε : ε ≤ a)
    (n : ℕ) {f : C(unitInterval, ℝ)} (hStart : f 0 ≤ c+a) :
    f ∈ unitIntervalAlternatingHitSet a c (n+1) true ∩ unitIntervalEndpointBand c ε ↔
      unitIntervalReflectFirstHit (c+a) f ∈
        unitIntervalAlternatingHitSet a (c+2*a) n true ∩ unitIntervalEndpointBand (c+2*a) ε := by
  simpa only [abs_zero,sub_zero,add_zero] using
    unitIntervalAlternatingHitSet_mem_inter_endpointBand_iff_reflect_offset
      (d:=0) ha (by simpa only [abs_zero,sub_zero] using hε) n hStart

end NHBandPoisson
