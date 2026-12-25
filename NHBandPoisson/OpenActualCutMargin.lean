module

public import NHBandPoisson.BoxIntervalTailGeometry

/-! On an open chain only bonds that actually leave the principal
interval enter the distance to a cut. -/

@[expose] public section

namespace NHBandPoisson

variable {W ℓ r : ℕ}

def openIntervalCutMargin (ℓ s : ℕ) (a : Fin r) : ℕ :=
  min (if s=0 then ℓ else a.val) (if s+r=ℓ then ℓ else r-1-a.val)

theorem openIntervalCutMargin_le_crossing (s : ℕ) (hr : s+r≤ℓ) (a : Site W r)
    (u : Site W r) (v : RestrictionExterior (boxIntervalSiteEmbedding W s hr))
    (hu : OpenAdjacent (boxIntervalSiteEmbedding W s hr u).1 v.val.1) :
    openIntervalCutMargin ℓ s a.1 ≤ openBlockDistance a.1 u.1 := by
  have hOut := mt (mem_range_boxIntervalSiteEmbedding_iff s hr v.val).mpr v.property
  have hv := v.val.1.isLt
  have hU := u.1.isLt
  have hA := a.1.isLt
  have hAdj : s+u.1.val=v.val.1.val ∨ s+u.1.val+1=v.val.1.val ∨ v.val.1.val+1=s+u.1.val := by
    rcases hu with h | h | h
    · exact Or.inl (congrArg Fin.val h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  by_cases h : v.val.1.val<s
  · have hs : s≠0 := by omega
    have hu₀ : u.1.val=0 := by omega
    refine (min_le_left _ _).trans ?_
    simp only [hs,ite_false,openBlockDistance,hu₀,Nat.sub_zero,Nat.zero_sub,add_zero,le_refl]
  · have hs : s+r≠ℓ := by omega
    have hu₀ : u.1.val+1=r := by omega
    refine (min_le_right _ _).trans ?_
    simp only [hs,ite_false,openBlockDistance]
    omega

theorem openIntervalCutMargin_lt_exterior (s : ℕ) (hr : s+r≤ℓ) (a : Site W r)
    (x : Site W ℓ) (hx : x∉Set.range (boxIntervalSiteEmbedding W s hr)) :
    openIntervalCutMargin ℓ s a.1 < openBlockDistance (boxIntervalSiteEmbedding W s hr a).1 x.1 := by
  have hOut := mt (mem_range_boxIntervalSiteEmbedding_iff s hr x).mpr hx
  have hX := x.1.isLt
  have hA := a.1.isLt
  change openIntervalCutMargin ℓ s a.1 < s+a.1.val-x.1.val+(x.1.val-(s+a.1.val))
  by_cases h : x.1.val<s
  · have hs : s≠0 := by omega
    have hle : openIntervalCutMargin ℓ s a.1≤a.1.val := by
      unfold openIntervalCutMargin
      rw [ite_eq_right hs]
      exact min_le_left ..
    omega
  · have hs : s+r≠ℓ := by omega
    have hle : openIntervalCutMargin ℓ s a.1≤r-1-a.1.val := by
      unfold openIntervalCutMargin
      rw [ite_eq_right hs]
      exact min_le_right ..
    omega

theorem openIntervalCutMargin_sub_one_le_neighbor_crossing (s : ℕ) (hr : s+r≤ℓ)
    (a : Site W r) (y u : Site W r) (v : RestrictionExterior (boxIntervalSiteEmbedding W s hr))
    (hy : OpenAdjacent a.1 y.1) (h : OpenAdjacent (boxIntervalSiteEmbedding W s hr u).1 v.val.1) :
    openIntervalCutMargin ℓ s a.1-1≤openBlockDistance y.1 u.1 := by
  have h₁ := openIntervalCutMargin_le_crossing s hr a u v h
  have h₂ := openBlockDistance_triangle a.1 y.1 u.1
  have h₃ := openBlockDistance_le_one_of_adjacent hy
  omega

end NHBandPoisson
