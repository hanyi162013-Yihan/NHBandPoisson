module

public import NHBandPoisson.RevisedCoreComparison
public import NHBandPoisson.PeriodicPartitionLeafResidual
public import NHBandPoisson.RingFirstBlockStep
public import NHBandPoisson.RowMassRadialTail

/-! The cut matrix agrees row by row with the periodic matrix in the
interior of any leaf. The resolvent difference therefore solves the
homogeneous equations there, including the source row. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal Matrix Topology

namespace NHBandPoisson

variable {W L n : ℕ}

theorem revisedCore_interior_adjacent {s : ℕ} (hl : s+n ≤ L)
    (b : Fin n) (hb : 0 < b.val) (hb' : b.val+1 < n)
    (c : Fin L) (ha : Adjacent (boxIntervalBlockEmbedding s hl b) c) :
    OpenAdjacent (boxIntervalBlockEmbedding s hl b) c ∧ s ≤ c.val ∧ c.val < s+n := by
  let a := boxIntervalBlockEmbedding s hl b
  have he : a.val = s+b.val := rfl
  change OpenAdjacent a c ∧ _
  change Adjacent a c at ha
  rcases ha with h|h|h
  · subst c
    exact ⟨Or.inl rfl,by omega,by omega⟩
  · rw [Nat.mod_eq_of_lt (by omega : a.val+1 < L)] at h
    exact ⟨Or.inr (Or.inl h),by omega,by omega⟩
  · have hc : c.val+1 < L := by
      by_contra! hh
      rw [show c.val+1=L by omega,Nat.mod_self] at h
      omega
    rw [Nat.mod_eq_of_lt hc] at h
    exact ⟨Or.inr (Or.inr h),by omega,by omega⟩

theorem revisedCore_interior_row (P : OpenPathPartition L) (j : P.Leaf)
    (X : BandMatrix W L) (hX : ringPathSupportedMatrix X)
    (x : Site W (P.leafLength j)) (hx : 0 < x.1.val) (hx' : x.1.val+1 < P.leafLength j)
    (y : Site W L) :
    P.decoupledMatrix (cutPeriodicWrap X) (P.leafSiteEmbedding W j x) y =
      X (P.leafSiteEmbedding W j x) y := by
  let u := P.leafSiteEmbedding W j x
  by_cases ha : Adjacent u.1 y.1
  · obtain ⟨ho,hlo,hhi⟩ := revisedCore_interior_adjacent
      (P.leafStart_add_leafLength_le j) x.1 hx hx' y.1 ha
    have he : P.leafIndex u = P.leafIndex y :=
      (P.leafIndex_leafSiteEmbedding j x).trans (P.leafIndex_eq_of_block_mem j y hlo hhi).symm
    rw [P.decoupledMatrix_apply_same_leaf _ he]
    exact ite_eq_left ho
  · rcases P.decoupledRing_entry_eq_or_zero X u y with h|h
    · exact h
    · exact h.trans (hX _ _ ha).symm

theorem revisedCore_interior_mulVec (P : OpenPathPartition L) (j : P.Leaf)
    (X : BandMatrix W L) (w : ℂ) (hX : ringPathSupportedMatrix X)
    (v : BandVector W L) (x : Site W (P.leafLength j))
    (hx : 0 < x.1.val) (hx' : x.1.val+1 < P.leafLength j) :
    (shiftedBandMatrix (revisedCoreLeaf P j X) w *ᵥ P.leafRestriction j v) x =
      (shiftedBandMatrix X w *ᵥ v) (P.leafSiteEmbedding W j x) := by
  simp only [revisedCoreLeaf,shiftedBandMatrix,Matrix.sub_mulVec,Pi.sub_apply,
    Matrix.smul_mulVec,Matrix.one_mulVec,P.leafMatrix_mulVec_leafRestriction]
  congr 1
  exact Finset.sum_congr rfl (fun y _ ↦
    congrArg (fun z ↦ z * v y) (revisedCore_interior_row P j X hX x hx hx' y))

def revisedCoreColumn (X : BandMatrix W L) (w : ℂ) (i : Site W L) :=
  (shiftedBandMatrix X w)⁻¹.col i

theorem revisedCoreColumn_equations (X : BandMatrix W L) (w : ℂ)
    (hX : (shiftedBandMatrix X w).det ≠ 0) (i x : Site W L) :
    (shiftedBandMatrix X w *ᵥ revisedCoreColumn X w i) x = if x=i then 1 else 0 := by
  have h := Matrix.mul_nonsing_inv (shiftedBandMatrix X w) (isUnit_iff_ne_zero.mpr hX)
  change (shiftedBandMatrix X w * (shiftedBandMatrix X w)⁻¹) x i = _
  rw [h,Matrix.one_apply]

def revisedCoreResidual (P : OpenPathPartition L) (j : P.Leaf)
    (i : Site W (P.leafLength j)) (w : ℂ) (X : BandMatrix W L) :=
  P.leafRestriction j (revisedCoreColumn X w (P.leafSiteEmbedding W j i)) -
    revisedCoreColumn (revisedCoreLeaf P j X) w i

theorem revisedCoreResidual_equations (P : OpenPathPartition L) (j : P.Leaf)
    (i : Site W (P.leafLength j)) (w : ℂ) (X : BandMatrix W L)
    (hX : ringPathSupportedMatrix X) (hDet : (shiftedBandMatrix X w).det ≠ 0)
    (hQ : (shiftedBandMatrix (revisedCoreLeaf P j X) w).det ≠ 0)
    (x : Site W (P.leafLength j)) (hx : 0 < x.1.val) (hx' : x.1.val+1 < P.leafLength j) :
    (shiftedBandMatrix (revisedCoreLeaf P j X) w *ᵥ revisedCoreResidual P j i w X) x = 0 := by
  rw [revisedCoreResidual,Matrix.mulVec_sub,Pi.sub_apply,
    revisedCore_interior_mulVec P j X w hX _ _ hx hx',
    revisedCoreColumn_equations _ _ hDet,revisedCoreColumn_equations _ _ hQ]
  simp only [(P.leafSiteEmbedding W j).injective.eq_iff,sub_self]

theorem ae_revisedCoreResidual_equations (hW : 0 < W) (P : OpenPathPartition L) (j : P.Leaf)
    (i : Site W (P.leafLength j)) (w : ℂ) :
    ∀ᵐ X ∂matrixLaw W L, ∀ x : Site W (P.leafLength j),
    0 < x.1.val → x.1.val+1 < P.leafLength j →
    (shiftedBandMatrix (revisedCoreLeaf P j X) w *ᵥ revisedCoreResidual P j i w X) x = 0 := by
  filter_upwards [ae_ringMatrixLaw_supported W L,ae_ring_shiftedBandMatrix_det_ne_zero hW w,
    (measurePreserving_revisedCoreLeaf W P j).quasiMeasurePreserving.ae
      (ae_open_shiftedBandMatrix_det_ne_zero hW w)] with X hx hd hq
  exact revisedCoreResidual_equations P j i w X hx hd hq

abbrev RevisedCoreIndex (W : ℕ) (b : Fin n) :=
  {y : Site W n // OpenAdjacent b y.1}

def revisedCoreWindow (b : Fin n) (v : BandVector W n) :
    EuclideanSpace ℂ (RevisedCoreIndex W b) :=
  WithLp.toLp 2 (fun y ↦ v y.val)

theorem revisedCoreWindow_sub (b : Fin n) (v u : BandVector W n) :
    revisedCoreWindow b (v-u) = revisedCoreWindow b v - revisedCoreWindow b u := rfl

def revisedCoreRingWindow (P : OpenPathPartition L) (j : P.Leaf)
    (i : Site W (P.leafLength j)) (b : Fin (P.leafLength j)) (w : ℂ) (X : BandMatrix W L) :=
  revisedCoreWindow b (P.leafRestriction j (revisedCoreColumn X w (P.leafSiteEmbedding W j i)))

def revisedCoreOpenWindow (i : Site W n) (b : Fin n) (w : ℂ) (Q : BandMatrix W n) :=
  revisedCoreWindow b (revisedCoreColumn Q w i)

theorem revisedCoreNorm_ring_eq (P : OpenPathPartition L) (j : P.Leaf)
    (i : Site W (P.leafLength j)) (b : Fin (P.leafLength j)) (w : ℂ) (X : BandMatrix W L) :
    revisedCoreNorm (P.leafSiteEmbedding W j) i b w X =
      ‖revisedCoreRingWindow P j i b w X‖ / Real.sqrt W := rfl

theorem revisedCoreNorm_open_eq (i : Site W n) (b : Fin n) (w : ℂ) (Q : BandMatrix W n) :
    revisedCoreNorm (Function.Embedding.refl _) i b w Q =
      ‖revisedCoreOpenWindow i b w Q‖ / Real.sqrt W := rfl

theorem revisedCoreDifference_eq_window (P : OpenPathPartition L) (j : P.Leaf)
    (i : Site W (P.leafLength j)) (w : ℂ) (X : BandMatrix W L) :
    revisedCoreDifference P j i w X =
      ‖revisedCoreWindow i.1 (revisedCoreResidual P j i w X)‖ / Real.sqrt W := by
  unfold revisedCoreDifference poissonOpenColumnDifference poissonResolventDifference
  rw [zero_div,add_zero,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),div_eq_inv_mul]
  rfl

end NHBandPoisson
