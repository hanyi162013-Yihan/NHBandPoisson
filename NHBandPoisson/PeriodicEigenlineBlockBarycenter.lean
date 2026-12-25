module

public import NHBandPoisson.PhysicalLeafWindowCounts

/-! The barycenter of an eigenline's block mass is close to a piece
carrying almost all of that mass. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

variable {W L : ℕ}

def blockCoordinate (b : Fin L) : ℝ := (b.val:ℝ)/(L:ℝ)

theorem blockCoordinate_mem_unitInterval (b : Fin L) : blockCoordinate b∈Icc (0:ℝ) 1 := by
  have hL : (0:ℝ)<L := by exact_mod_cast (Nat.zero_lt_of_lt b.isLt)
  refine ⟨div_nonneg (Nat.cast_nonneg _) hL.le,?_⟩
  apply (div_le_iff₀ hL).mpr
  rw [one_mul]
  exact_mod_cast b.isLt.le

def blockBarycenter (v : BandVector W L) : ℝ :=
  ∑ b : Fin L,blockCoordinate b*blockMass v b

theorem blockBarycenter_mem_unitInterval {v : BandVector W L} (hv : totalMass v=1) :
    blockBarycenter v∈Icc (0:ℝ) 1 := by
  have hMass b : 0≤blockMass v b := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨Finset.sum_nonneg (fun b _ ↦ mul_nonneg (blockCoordinate_mem_unitInterval b).1 (hMass b)),?_⟩
  rw [← hv]
  exact Finset.sum_le_sum (fun b _ ↦ mul_le_of_le_one_left (hMass b) (blockCoordinate_mem_unitInterval b).2)

theorem OpenPathPartition.abs_blockCoordinate_sub_leafStart_le (P : OpenPathPartition L)
    (i : P.Leaf) {b : Fin L} (hb : b∈P.leafBlocks i) :
    |blockCoordinate b-(P.leafStart i:ℝ)/(L:ℝ)|≤(P.leafLength i:ℝ)/(L:ℝ) := by
  have hL : (0:ℝ)<L := by exact_mod_cast (Nat.zero_lt_of_lt b.isLt)
  obtain ⟨ha,hb'⟩ := (Finset.mem_filter.mp hb).2
  have ha' : (P.leafStart i:ℝ)≤b.val := by exact_mod_cast ha
  have hb'' : (b.val:ℝ)≤(P.leafStart i:ℝ)+(P.leafLength i:ℝ) := by exact_mod_cast hb'.le
  unfold blockCoordinate
  rw [← sub_div,abs_of_nonneg (div_nonneg (sub_nonneg.mpr ha') hL.le)]
  exact div_le_div_of_nonneg_right (by linarith) hL.le

theorem OpenPathPartition.abs_blockBarycenter_sub_leafStart_le (P : OpenPathPartition L)
    (hL : 0<L) (i : P.Leaf) {v : BandVector W L} (hv : totalMass v=1)
    {ε : ℝ} (hMass : 1-ε≤∑ b∈P.leafBlocks i,blockMass v b) :
    |blockBarycenter v-(P.leafStart i:ℝ)/(L:ℝ)|≤(P.leafLength i:ℝ)/(L:ℝ)+ε := by
  classical
  let U := P.leafBlocks i
  let V : Finset (Fin L) := Finset.univ\U
  let t := (P.leafStart i:ℝ)/(L:ℝ)
  let d := (P.leafLength i:ℝ)/(L:ℝ)
  have ht : t∈Icc (0:ℝ) 1 := by
    have hL' : (0:ℝ)<L := by exact_mod_cast hL
    refine ⟨div_nonneg (Nat.cast_nonneg _) hL'.le,?_⟩
    apply (div_le_iff₀ hL').mpr
    rw [one_mul]
    exact_mod_cast (Nat.le_add_right (P.leafStart i) (P.leafLength i)).trans (P.leafStart_add_leafLength_le i)
  have hD : 0≤d := by dsimp [d]; positivity
  have hPos b : 0≤blockMass v b := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSumU : (∑ b∈U,blockMass v b)≤1 := by
    rw [← hv]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ ↦ hPos b
  have hSumV : (∑ b∈V,blockMass v b)≤ε := by
    have hPartition : (∑ b∈V,blockMass v b)+(∑ b∈U,blockMass v b)=1 := by
      rw [Finset.sum_sdiff (Finset.subset_univ U)]
      exact hv
    linarith only [hPartition,hMass]
  have hDiff : blockBarycenter v-t=∑ b,(blockCoordinate b-t)*blockMass v b := by
    simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,blockBarycenter]
    rw [show (∑ b,blockMass v b)=1 from hv,mul_one]
  rw [show (P.leafStart i:ℝ)/(L:ℝ)=t from rfl,hDiff]
  let f (b : Fin L) := |blockCoordinate b-t| * blockMass v b
  calc
    _≤∑ b,|((blockCoordinate b-t)*blockMass v b)| := Finset.abs_sum_le_sum_abs _ _
    _=∑ b,f b := by simp only [f,abs_mul,abs_of_nonneg (hPos _)]
    _=(∑ b∈V,f b)+∑ b∈U,f b := (Finset.sum_sdiff (Finset.subset_univ U)).symm
    _≤(∑ b∈V,blockMass v b)+∑ b∈U,d*blockMass v b := by
      apply add_le_add
      · apply Finset.sum_le_sum
        intro b _
        have h : |blockCoordinate b-t|≤1 := by
          obtain ⟨h₀,h₁⟩ := blockCoordinate_mem_unitInterval b
          rw [abs_le]
          constructor <;> linarith only [h₀,h₁,ht.1,ht.2]
        exact mul_le_of_le_one_left (hPos b) h
      · exact Finset.sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_right
          (P.abs_blockCoordinate_sub_leafStart_le i hb) (hPos b)
    _≤ε+d*1 := by
      rw [← Finset.mul_sum]
      exact add_le_add hSumV (mul_le_mul_of_nonneg_left hSumU hD)
    _=_ := by rw [mul_one,add_comm]

def orderedRightLineBlockBarycenter (A : BandMatrix W L)
    (j : Fin (Fintype.card (Site W L))) : ℝ :=
  ∑ b : Fin L,blockCoordinate b*markedBlockMass (orderedRightLine A j) b

theorem measurable_orderedRightLineBlockBarycenter (j : Fin (Fintype.card (Site W L))) :
    Measurable (fun (A : BandMatrix W L) ↦ orderedRightLineBlockBarycenter A j) :=
  Finset.measurable_fun_sum _ fun b _ ↦
    ((continuous_markedBlockMass b).measurable.comp (measurable_orderedRightLine j)).const_mul _

theorem orderedRightLineBlockBarycenter_lineProjector {A : BandMatrix W L}
    {j : Fin (Fintype.card (Site W L))} {v : BandVector W L}
    (h : orderedRightLine A j=lineProjector v) :
    orderedRightLineBlockBarycenter A j=blockBarycenter v := by
  simp only [orderedRightLineBlockBarycenter,h,markedBlockMass_lineProjector,blockBarycenter]

end NHBandPoisson
