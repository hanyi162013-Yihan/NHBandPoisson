module

public import NHBandPoisson.BoxIntervalCutGeometry
public import NHBandPoisson.RingDeletedBlockDecay

/-! Distance to a principal interval's exterior and comparison of the
distances of retained sites in the large and small boxes. -/

@[expose] public section

namespace NHBandPoisson

variable {W ℓ r : ℕ}

theorem openBlockDistance_boxInterval_eq (s : ℕ) (h : s+r≤ℓ) (a x : Site W r) :
    openBlockDistance (boxIntervalSiteEmbedding W s h a).1 (boxIntervalSiteEmbedding W s h x).1 =
      openBlockDistance a.1 x.1 := by
  unfold openBlockDistance
  change s+a.1.val-(s+x.1.val)+(s+x.1.val-(s+a.1.val))=_
  omega

private theorem cyclicBlockDistance_eq_min_open_of_le [NeZero ℓ] (i j : Fin ℓ) (h : i.val≤j.val) :
    cyclicBlockDistance i j = min (j.val-i.val) (ℓ-(j.val-i.val)) := by
  have hVal (k : Fin ℓ) : ((ZMod.finEquiv ℓ) k).val=k.val := by
    cases ℓ with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => rfl
  rw [cyclicBlockDistance,ZMod.valMinAbs_natAbs_eq_min,hVal,Fin.val_sub]
  have hEq : ℓ-i.val+j.val=ℓ+(j.val-i.val) := by have := i.isLt; omega
  rw [hEq,Nat.add_mod_left,Nat.mod_eq_of_lt (by have := j.isLt; omega)]

theorem cyclicBlockDistance_eq_min_open [NeZero ℓ] (i j : Fin ℓ) :
    cyclicBlockDistance i j = min (openBlockDistance i j) (ℓ-openBlockDistance i j) := by
  by_cases h : i.val≤j.val
  · rw [cyclicBlockDistance_eq_min_open_of_le i j h,openBlockDistance,Nat.sub_eq_zero_of_le h,zero_add]
  · rw [cyclicBlockDistance_comm,cyclicBlockDistance_eq_min_open_of_le j i (by omega),
      openBlockDistance,Nat.sub_eq_zero_of_le (by omega : j.val ≤ i.val),add_zero]

theorem cyclicBlockDistance_boxInterval_le [NeZero ℓ] (s : ℕ) (h : s+r≤ℓ) (a x : Site W r) :
    cyclicBlockDistance (boxIntervalSiteEmbedding W s h a).1 (boxIntervalSiteEmbedding W s h x).1 ≤
      openBlockDistance a.1 x.1 := by
  rw [cyclicBlockDistance_eq_min_open,openBlockDistance_boxInterval_eq s h]
  exact min_le_left ..

theorem blockDistanceToIntervalEnds_lt_openExterior (s : ℕ) (h : s+r≤ℓ) (a : Site W r)
    (x : Site W ℓ) (hx : x∉Set.range (boxIntervalSiteEmbedding W s h)) :
    blockDistanceToIntervalEnds a.1<openBlockDistance (boxIntervalSiteEmbedding W s h a).1 x.1 := by
  have hOut := mt (mem_range_boxIntervalSiteEmbedding_iff s h x).mpr hx
  have hL : blockDistanceToIntervalEnds a.1≤a.1.val := min_le_left ..
  have hR : blockDistanceToIntervalEnds a.1≤r-1-a.1.val := min_le_right ..
  have ha := a.1.isLt
  unfold openBlockDistance
  change blockDistanceToIntervalEnds a.1<s+a.1.val-x.1.val+(x.1.val-(s+a.1.val))
  omega

theorem blockDistanceToIntervalEnds_lt_cyclicExterior [NeZero ℓ] (s : ℕ) (h : s+r≤ℓ)
    (a : Site W r) (x : Site W ℓ) (hx : x∉Set.range (boxIntervalSiteEmbedding W s h)) :
    blockDistanceToIntervalEnds a.1<cyclicBlockDistance (boxIntervalSiteEmbedding W s h a).1 x.1 := by
  rw [cyclicBlockDistance_eq_min_open,lt_min_iff]
  refine ⟨blockDistanceToIntervalEnds_lt_openExterior s h a x hx,?_⟩
  have hL : blockDistanceToIntervalEnds a.1≤a.1.val := min_le_left ..
  have hR : blockDistanceToIntervalEnds a.1≤r-1-a.1.val := min_le_right ..
  have ha := a.1.isLt
  have hx' := x.1.isLt
  unfold openBlockDistance
  change blockDistanceToIntervalEnds a.1<ℓ-(s+a.1.val-x.1.val+(x.1.val-(s+a.1.val)))
  omega

end NHBandPoisson
