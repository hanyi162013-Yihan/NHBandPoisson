module

public import NHBandPoisson.RectangleSpectralCount

/-! The observation rectangles are bounded continuity sets for planar
Lebesgue measure. The argument allows closed edges, half-open edges,
and degenerate rectangles. Disjoint interiors suffice for null overlap. -/

@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal

namespace NHBandPoisson

variable {a b c d : ℝ}

theorem isCompact_planarClosedRectangle (a b c d : ℝ) :
    IsCompact (planarClosedRectangle a b c d) :=
  Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
    (isCompact_Icc.prod isCompact_Icc)

theorem measurableSet_planarClosedRectangle (a b c d : ℝ) :
    MeasurableSet (planarClosedRectangle a b c d) :=
  (isCompact_planarClosedRectangle a b c d).measurableSet

theorem interior_planarClosedRectangle (a b c d : ℝ) :
    interior (planarClosedRectangle a b c d) = planarRectangle a b c d := by
  change interior (Complex.equivRealProdCLM.toHomeomorph ⁻¹' (Icc a b ×ˢ Icc c d)) =
    Complex.equivRealProdCLM.toHomeomorph ⁻¹' (Ioo a b ×ˢ Ioo c d)
  rw [← Homeomorph.preimage_interior,interior_prod_eq,interior_Icc,interior_Icc]

theorem planarRectangle_subset_closed (a b c d : ℝ) :
    planarRectangle a b c d ⊆ planarClosedRectangle a b c d := by
  rw [← interior_planarClosedRectangle]
  exact interior_subset

/-- The left and bottom edges are included, the right and top excluded. -/
def planarHalfOpenRectangle (a b c d : ℝ) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹' (Ico a b ×ˢ Ico c d)

@[simp] theorem mem_planarHalfOpenRectangle {z : ℂ} :
    z ∈ planarHalfOpenRectangle a b c d ↔ (a ≤ z.re ∧ z.re < b) ∧ (c ≤ z.im ∧ z.im < d) := Iff.rfl

theorem measurableSet_planarHalfOpenRectangle (a b c d : ℝ) :
    MeasurableSet (planarHalfOpenRectangle a b c d) :=
  Complex.measurableEquivRealProd.measurable (measurableSet_Ico.prod measurableSet_Ico)

theorem planarRectangle_subset_halfOpen (a b c d : ℝ) :
    planarRectangle a b c d ⊆ planarHalfOpenRectangle a b c d :=
  fun _ h ↦ ⟨⟨h.1.1.le,h.1.2⟩,⟨h.2.1.le,h.2.2⟩⟩

theorem planarHalfOpenRectangle_subset_closed (a b c d : ℝ) :
    planarHalfOpenRectangle a b c d ⊆ planarClosedRectangle a b c d :=
  fun _ h ↦ ⟨⟨h.1.1,h.1.2.le⟩,⟨h.2.1,h.2.2.le⟩⟩

theorem isBounded_planarClosedRectangle (a b c d : ℝ) :
    Bornology.IsBounded (planarClosedRectangle a b c d) :=
  (isCompact_planarClosedRectangle a b c d).isBounded

theorem isBounded_planarRectangle (a b c d : ℝ) :
    Bornology.IsBounded (planarRectangle a b c d) :=
  (isBounded_planarClosedRectangle a b c d).subset (planarRectangle_subset_closed a b c d)

theorem isBounded_planarHalfOpenRectangle (a b c d : ℝ) :
    Bornology.IsBounded (planarHalfOpenRectangle a b c d) :=
  (isBounded_planarClosedRectangle a b c d).subset (planarHalfOpenRectangle_subset_closed a b c d)

theorem interior_of_planarRectangle {S : Set ℂ} (hs : planarRectangle a b c d ⊆ S)
    (ht : S ⊆ planarClosedRectangle a b c d) :
    interior S = planarRectangle a b c d := by
  refine (interior_mono ht |>.trans_eq (interior_planarClosedRectangle a b c d)).antisymm ?_
  have ho : IsOpen (planarRectangle a b c d) := by
    rw [← interior_planarClosedRectangle]
    exact isOpen_interior
  exact interior_maximal hs ho

theorem volume_frontier_of_planarRectangle (hab : a ≤ b) (hcd : c ≤ d)
    {S : Set ℂ} (hs : planarRectangle a b c d ⊆ S) (ht : S ⊆ planarClosedRectangle a b c d) :
    volume (frontier S) = 0 := by
  apply measure_mono_null _ (volume_planarRectangleBoundary hab hcd)
  rw [frontier,interior_of_planarRectangle hs ht]
  exact sdiff_subset_sdiff (closure_minimal ht (isCompact_planarClosedRectangle a b c d).isClosed)
    Subset.rfl

theorem volume_frontier_planarRectangle (hab : a ≤ b) (hcd : c ≤ d) :
    volume (frontier (planarRectangle a b c d)) = 0 :=
  volume_frontier_of_planarRectangle hab hcd Subset.rfl (planarRectangle_subset_closed _ _ _ _)

theorem volume_frontier_planarClosedRectangle (hab : a ≤ b) (hcd : c ≤ d) :
    volume (frontier (planarClosedRectangle a b c d)) = 0 :=
  volume_frontier_of_planarRectangle hab hcd (planarRectangle_subset_closed _ _ _ _) Subset.rfl

theorem volume_frontier_planarHalfOpenRectangle (hab : a ≤ b) (hcd : c ≤ d) :
    volume (frontier (planarHalfOpenRectangle a b c d)) = 0 :=
  volume_frontier_of_planarRectangle hab hcd (planarRectangle_subset_halfOpen _ _ _ _)
    (planarHalfOpenRectangle_subset_closed _ _ _ _)

theorem volume_planarHalfOpenRectangle (hab : a ≤ b) (hcd : c ≤ d) :
    volume (planarHalfOpenRectangle a b c d) = ENNReal.ofReal ((b-a)*(d-c)) :=
  ((measure_mono (planarHalfOpenRectangle_subset_closed a b c d)).trans_eq
    (volume_planarClosedRectangle hab hcd)).antisymm
      ((volume_planarRectangle hab hcd).symm.trans_le
        (measure_mono (planarRectangle_subset_halfOpen a b c d)))

theorem volumeReal_planarRectangle (hab : a ≤ b) (hcd : c ≤ d) :
    volume.real (planarRectangle a b c d) = (b-a)*(d-c) := by
  rw [Measure.real,volume_planarRectangle hab hcd,
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd))]

theorem volumeReal_planarClosedRectangle (hab : a ≤ b) (hcd : c ≤ d) :
    volume.real (planarClosedRectangle a b c d) = (b-a)*(d-c) := by
  rw [Measure.real,volume_planarClosedRectangle hab hcd,
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd))]

theorem volumeReal_planarHalfOpenRectangle (hab : a ≤ b) (hcd : c ≤ d) :
    volume.real (planarHalfOpenRectangle a b c d) = (b-a)*(d-c) := by
  rw [Measure.real,volume_planarHalfOpenRectangle hab hcd,
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd))]

variable {I : Type*} {B : I → Set ℂ}

theorem pairwise_null_overlap_of_disjoint (h : Pairwise (Disjoint on B)) :
    Pairwise (fun i j ↦ volume (B i ∩ B j) = 0) := by
  intro i j hij
  rw [disjoint_iff_inter_eq_empty.mp (h hij),measure_empty]

theorem pairwise_null_overlap_of_disjoint_interior (hB : ∀ i, volume (frontier (B i)) = 0)
    (h : Pairwise (Disjoint on fun i ↦ interior (B i))) :
    Pairwise (fun i j ↦ volume (B i ∩ B j) = 0) := by
  intro i j hij
  apply measure_mono_null _ (measure_union_null (hB i) (hB j))
  rintro z ⟨hi,hj⟩
  by_cases hx : z ∈ interior (B i)
  · exact Or.inr ⟨subset_closure hj,disjoint_left.mp (h hij) hx⟩
  · exact Or.inl ⟨subset_closure hi,hx⟩

theorem pairwise_null_overlap_of_disjoint_rectangles {a b c d : I → ℝ}
    (hab : ∀ i, a i ≤ b i) (hcd : ∀ i, c i ≤ d i)
    (hs : ∀ i, planarRectangle (a i) (b i) (c i) (d i) ⊆ B i)
    (ht : ∀ i, B i ⊆ planarClosedRectangle (a i) (b i) (c i) (d i))
    (h : Pairwise (Disjoint on fun i ↦ planarRectangle (a i) (b i) (c i) (d i))) :
    Pairwise (fun i j ↦ volume (B i ∩ B j) = 0) := by
  apply pairwise_null_overlap_of_disjoint_interior
    (fun i ↦ volume_frontier_of_planarRectangle (hab i) (hcd i) (hs i) (ht i))
  simp_rw [fun i ↦ interior_of_planarRectangle (hs i) (ht i)]
  exact h

end NHBandPoisson
