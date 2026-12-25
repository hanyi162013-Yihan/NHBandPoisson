module

public import NHBandPoisson.CyclicBlockGeometry
public import NHBandPoisson.ProfileIntensity

/-! Consecutive sites in block order and the mass contained in them. -/

@[expose] public section

open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing

namespace NHBandPoisson

/-- The site indexing in which all sites of one block are consecutive. -/
def linearSiteIndex (W ℓ : ℕ) : Site W ℓ ≃ Fin (ℓ * W) := finProdFinEquiv

/-- A cyclic interval consisting of `L` consecutive site indices. -/
def cyclicSiteInterval (W ℓ : ℕ) [NeZero (ℓ * W)] (a : ℤ) (L : ℕ) : Finset (Site W ℓ) :=
  (Finset.range L).image (fun j : ℕ ↦ (linearSiteIndex W ℓ).symm ((a + (j : ℤ) : ℤ) : Fin (ℓ * W)))

theorem card_cyclicSiteInterval_le (W ℓ : ℕ) [NeZero (ℓ * W)] (a : ℤ) (L : ℕ) :
    (cyclicSiteInterval W ℓ a L).card ≤ L :=
  Finset.card_image_le.trans_eq (Finset.card_range _)

/-- Every site of the indicated block ball lies in the corresponding
consecutive site interval, with wraparound allowed. -/
theorem cyclicBlockBall_sites_subset (W ℓ : ℕ) [NeZero ℓ] [NeZero (ℓ * W)] (c : Fin ℓ) (r : ℕ) :
    cyclicBlockBall c r ×ˢ (Finset.univ : Finset (Fin W)) ⊆
      cyclicSiteInterval W ℓ (((c.val : ℤ) - r) * W) ((2 * r + 1) * W) := by
  rintro ⟨b,a⟩ hp
  obtain ⟨t, ht, hb⟩ := Finset.mem_image.mp (Finset.mem_product.mp hp).1
  have ht' := Finset.mem_Icc.mp ht
  let q := (t + (r : ℤ)).toNat
  have hq : (q : ℤ) = t + (r : ℤ) := Int.toNat_of_nonneg (by omega)
  have hq' : q ≤ 2 * r := by omega
  let j := q * W + a.val
  have hj : j < (2 * r + 1) * W := calc
    _ < q * W + W := Nat.add_lt_add_left a.isLt _
    _ = (q + 1) * W := (Nat.succ_mul _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add_right hq' _)
  have hbmod : (c.val : ℤ) + t ≡ (b.val : ℤ) [ZMOD (ℓ : ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ ℓ).mp
    have h : (((c.val : ℤ) + t : ℤ) : Fin ℓ) = ((b.val : ℤ) : Fin ℓ) := by
      simpa only [Int.cast_add, Int.cast_natCast, Fin.cast_val_eq_self] using hb
    simpa only [map_intCast] using congrArg (ZMod.finEquiv ℓ) h
  have hmod := (Int.ModEq.mul_right' (c := (W : ℤ)) hbmod).add_right (a.val : ℤ)
  have hm : ((c.val : ℤ) - r) * W + (j : ℤ) ≡
      ((linearSiteIndex W ℓ (b,a)).val : ℤ) [ZMOD ((ℓ * W : ℕ) : ℤ)] := by
    rw [show ((c.val : ℤ) - r) * W + (j : ℤ) = ((c.val : ℤ) + t) * W + a.val by
      unfold j
      push_cast
      rw [hq]
      ring,
      show ((linearSiteIndex W ℓ (b,a)).val : ℤ) = (b.val : ℤ) * W + a.val by
        change ((a.val + W * b.val : ℕ) : ℤ) = _
        push_cast
        ring, Nat.cast_mul]
    exact hmod
  apply Finset.mem_image.mpr
  refine ⟨j, Finset.mem_range.mpr hj, ?_⟩
  apply (linearSiteIndex W ℓ).injective
  rw [Equiv.apply_symm_apply]
  have hcast := (ZMod.intCast_eq_intCast_iff _ _ (ℓ * W)).mpr hm
  apply (ZMod.finEquiv (ℓ * W)).injective
  rw [map_intCast]
  have hright : ZMod.finEquiv (ℓ * W) (linearSiteIndex W ℓ (b,a)) =
      (((linearSiteIndex W ℓ (b,a)).val : ℕ) : ZMod (ℓ * W)) := by
    conv_lhs => rw [← Fin.cast_val_eq_self (linearSiteIndex W ℓ (b,a)), map_natCast]
  rw [hright]
  simpa only [Int.cast_natCast] using hcast

/-- Mass of the marked unit eigenline on a set of sites. -/
noncomputable def markedSiteMass {W ℓ : ℕ} (P : BandMatrix W ℓ) (S : Finset (Site W ℓ)) : ℝ :=
  ∑ i ∈ S, (P i i).re

theorem continuous_markedSiteMass {W ℓ : ℕ} (S : Finset (Site W ℓ)) :
    Continuous (fun P : BandMatrix W ℓ ↦ markedSiteMass P S) :=
  continuous_finsetSum _ fun i _ ↦ Complex.continuous_re.comp (continuous_id.matrix_elem i i)

theorem markedSiteMass_lineProjector {W ℓ : ℕ} (v : BandVector W ℓ) (S : Finset (Site W ℓ)) :
    markedSiteMass (lineProjector v) S = ∑ i ∈ S, ‖v i‖ ^ 2 := by
  simp only [markedSiteMass, lineProjector_apply_diag]

theorem markedSiteMass_wholeBlocks {W ℓ : ℕ} (P : BandMatrix W ℓ) (S : Finset (Fin ℓ)) :
    markedSiteMass P (S ×ˢ Finset.univ) = ∑ b ∈ S, markedBlockMass P b := by
  rw [markedSiteMass, Finset.sum_product]
  rfl

end NHBandPoisson
