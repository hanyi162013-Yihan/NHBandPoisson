module

public import NHBandPoisson.SiteBlockDistance
public import NHBandPoisson.BoxIntervalTailGeometry
public import NHBandPoisson.CyclicLabelCollar

/-! A block cut collar gives a lower bound on the scalar site distance
from a bulk center to any site at the cut. -/

@[expose] public section

namespace NHBandPoisson

variable {W L : ℕ}

theorem blockDistance_mul_width_le_openSiteDistance_add_width (x y : Site W L) :
    W*openBlockDistance x.1 y.1≤openSiteDistance x y+W := by
  rw [openBlockDistance_eq_natAbs_sub,openSiteDistance,openBlockDistance_eq_natAbs_sub,
    linearSiteIndex_val_int,linearSiteIndex_val_int]
  let t : ℤ := (y.1.val:ℤ)-x.1.val
  let a : ℤ := (y.2.val:ℤ)-x.2.val
  change W*t.natAbs ≤ ((y.1.val:ℤ)*W+y.2.val-((x.1.val:ℤ)*W+x.2.val)).natAbs+W
  have he : (y.1.val:ℤ)*W+y.2.val-((x.1.val:ℤ)*W+x.2.val)=t*W+a := by dsimp [t,a]; ring
  rw [he,mul_comm W,← Int.natAbs_natCast W,← Int.natAbs_mul,Int.natAbs_natCast]
  have hA : a.natAbs≤W := by
    have hx := x.2.isLt
    have hy := y.2.isLt
    dsimp [a]
    omega
  calc
    _=((t*W+a)+(-a)).natAbs := by congr 1; ring
    _≤(t*W+a).natAbs+(-a).natAbs := Int.natAbs_add_le _ _
    _≤_ := by rw [Int.natAbs_neg]; exact Nat.add_le_add_left hA _

theorem blockDistance_mul_width_le_cyclicSiteDistance_add_width
    [NeZero L] [NeZero (L*W)] (x y : Site W L) :
    W*cyclicBlockDistance x.1 y.1≤cyclicSiteDistance x y+W := by
  let a := openBlockDistance x.1 y.1
  let b := openSiteDistance x y
  have ha : a≤L := by
    have hx := x.1.isLt
    have hy := y.1.isLt
    unfold a openBlockDistance
    omega
  have hUpper : b≤W*a+W := by simpa only [mul_add,mul_one] using openSiteDistance_le_blockDistance x y
  have hLower : W*a≤b+W := blockDistance_mul_width_le_openSiteDistance_add_width x y
  unfold cyclicSiteDistance
  rw [cyclicBlockDistance_eq_min_open,cyclicBlockDistance_eq_min_open]
  change W*min a (L-a)≤min b (L*W-b)+W
  rw [← min_add_add_right]
  apply le_min
  · exact (Nat.mul_le_mul_left W (min_le_left ..)).trans hLower
  · refine (Nat.mul_le_mul_left W (min_le_right ..)).trans ?_
    rw [Nat.mul_sub_left_distrib,mul_comm W L]
    omega

theorem outside_cyclicBlockBall_siteDistance_ge
    [NeZero L] [NeZero (L*W)] {x y : Site W L} {r : ℕ}
    (hy : y.1∉cyclicBlockBall x.1 r) :
    W*r≤cyclicSiteDistance x y := by
  have hz : r+1≤cyclicBlockDistance x.1 y.1 := by
    exact Nat.succ_le_of_lt (lt_of_not_ge (fun h ↦ hy (mem_cyclicBlockBall.mpr h)))
  have h := (Nat.mul_le_mul_left W hz).trans
    (blockDistance_mul_width_le_cyclicSiteDistance_add_width x y)
  simpa only [mul_add,mul_one,Nat.add_le_add_iff_right] using h

theorem outside_cyclicLabelCollar_siteDistance_ge {I : Type*} (f : Fin L → I)
    [NeZero L] [NeZero (L*W)] {x y : Site W L} {r s : ℕ} (hr : s≤r)
    (hx : x.1∉cyclicLabelCollar f r) (hy : y.1∈cyclicLabelCollar f s) :
    W*(r-s)≤cyclicSiteDistance x y := by
  apply outside_cyclicBlockBall_siteDistance_ge
  intro h
  obtain ⟨a,ha,hay⟩ := mem_cyclicLabelCollar.mp hy
  have hxy := mem_cyclicBlockBall.mp h
  rw [cyclicBlockDistance_comm] at hxy
  exact hx (mem_cyclicLabelCollar.mpr
    ⟨a,ha,(cyclicBlockDistance_triangle a y.1 x.1).trans (by omega)⟩)

end NHBandPoisson
