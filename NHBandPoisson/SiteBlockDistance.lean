module

public import NHBandPoisson.SiteMinorDistanceBounds
public import NHBandPoisson.CyclicSiteIntervals

/-! Relate scalar distance to block distance on the path and the ring. -/

@[expose] public section

open scoped Fin.IntCast Fin.NatCast Fin.CommRing

namespace NHBandPoisson

variable {W ℓ : ℕ}

def openSiteDistance (x y : Site W ℓ) : ℕ :=
  openBlockDistance (linearSiteIndex W ℓ x) (linearSiteIndex W ℓ y)

def cyclicSiteDistance [NeZero (ℓ*W)] (x y : Site W ℓ) : ℕ :=
  cyclicBlockDistance (linearSiteIndex W ℓ x) (linearSiteIndex W ℓ y)

theorem linearSiteIndex_val_int (x : Site W ℓ) :
    ((linearSiteIndex W ℓ x).val : ℤ) = (x.1.val : ℤ)*W+x.2.val := by
  change ((x.2.val+W*x.1.val : ℕ) : ℤ)=_
  push_cast
  ring

theorem openBlockDistance_eq_natAbs_sub (a b : Fin ℓ) :
    openBlockDistance a b = ((b.val : ℤ)-(a.val : ℤ)).natAbs := by
  unfold openBlockDistance
  omega

theorem openSiteDistance_le_blockDistance (x y : Site W ℓ) :
    openSiteDistance x y ≤ W*(openBlockDistance x.1 y.1+1) := by
  unfold openSiteDistance
  rw [openBlockDistance_eq_natAbs_sub,linearSiteIndex_val_int,linearSiteIndex_val_int]
  rw [show (y.1.val:ℤ)*W+y.2.val-((x.1.val:ℤ)*W+x.2.val) =
      ((y.1.val:ℤ)-x.1.val)*W+((y.2.val:ℤ)-x.2.val) by ring]
  refine (Int.natAbs_add_le _ _).trans ?_
  rw [Int.natAbs_mul,Int.natAbs_natCast,← openBlockDistance_eq_natAbs_sub,mul_add,mul_one,mul_comm W]
  have hx := x.2.isLt
  have hy := y.2.isLt
  omega

theorem cyclicSiteDistance_le_blockDistance [NeZero ℓ] [NeZero (ℓ*W)] (x y : Site W ℓ) :
    cyclicSiteDistance x y ≤ W*(cyclicBlockDistance x.1 y.1+1) := by
  let r := cyclicBlockDistance x.1 y.1
  obtain ⟨t,ht,hShift⟩ := Finset.mem_image.mp
    (show y.1 ∈ cyclicBlockBall x.1 r from mem_cyclicBlockBall.mpr le_rfl)
  have htr := Finset.mem_Icc.mp ht
  have hta : t.natAbs≤r := by omega
  let v := t*(W:ℤ)+((y.2.val:ℤ)-x.2.val)
  have hBlockMod : (x.1.val:ℤ)+t ≡ (y.1.val:ℤ) [ZMOD (ℓ:ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ ℓ).mp
    have hFin : (((x.1.val:ℤ)+t:ℤ):Fin ℓ)=((y.1.val:ℤ):Fin ℓ) := by
      simpa only [Int.cast_add,Int.cast_natCast,Fin.cast_val_eq_self] using hShift
    simpa only [map_intCast] using congrArg (ZMod.finEquiv ℓ) hFin
  have hSiteMod := (hBlockMod.mul_right' (c := (W:ℤ))).add_right (y.2.val:ℤ)
  have he : ((linearSiteIndex W ℓ x).val:ℤ)+v ≡ ((linearSiteIndex W ℓ y).val:ℤ) [ZMOD (ℓ*W:ℕ)] := by
    rw [linearSiteIndex_val_int,linearSiteIndex_val_int]
    unfold v
    rw [show (x.1.val:ℤ)*W+x.2.val+(t*W+(y.2.val-x.2.val)) =
      ((x.1.val:ℤ)+t)*W+y.2.val by ring, Nat.cast_mul]
    exact hSiteMod
  have hcast := (ZMod.intCast_eq_intCast_iff _ _ (ℓ*W)).mpr he
  have hsite : linearSiteIndex W ℓ x+(v:Fin (ℓ*W))=linearSiteIndex W ℓ y := by
    apply (ZMod.finEquiv (ℓ*W)).injective
    have he' (i : Fin (ℓ*W)) : ZMod.finEquiv (ℓ*W) i=(i.val : ZMod (ℓ*W)) := by
      conv_lhs => rw [← Fin.cast_val_eq_self i,map_natCast]
    rw [map_add,map_intCast,he',he']
    simpa only [Int.cast_add,Int.cast_natCast] using hcast
  refine (cyclicBlockDistance_le_natAbs_of_shift _ _ v hsite).trans ?_
  unfold v
  refine (Int.natAbs_add_le _ _).trans ?_
  rw [Int.natAbs_mul,Int.natAbs_natCast,mul_add,mul_one]
  have hx := x.2.isLt
  have hy := y.2.isLt
  exact add_le_add ((Nat.mul_le_mul_right W hta).trans_eq (mul_comm ..)) (by omega)

end NHBandPoisson
