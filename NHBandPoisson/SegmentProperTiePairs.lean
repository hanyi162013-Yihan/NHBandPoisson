module

public import NHBandPoisson.RealBisectorTime
public import NHBandPoisson.FiniteSegmentStrictWinner

/-! Proper equidistant pairs enumerate the nearest ties. At a
configuration with no triple ties the enumeration has no duplicates. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

def segmentPairTime {I : Type*} (x : I → ℂ) (p : I × I) : ℝ :=
  realBisectorTime (x p.1,x p.2)

def segmentProperTiePairs {I : Type*} [LT I] (x : I → ℂ) (r : ℝ) : Set (I × I) :=
  {p | p.1 < p.2 ∧ (x p.2).re ≠ (x p.1).re ∧ segmentPairTime x p ∈ Ioo 0 r ∧
    ∀ i : I, dist (x p.1) ((segmentPairTime x p) : ℂ) ≤ dist (x i) ((segmentPairTime x p) : ℂ)}

theorem measurable_segmentPairTime {Ω I : Type*} [MeasurableSpace Ω] {X : Ω → I → ℂ}
    (hX : ∀ i, Measurable (fun p ↦ X p i)) (ij : I × I) :
    Measurable (fun p ↦ segmentPairTime (X p) ij) :=
  measurable_realBisectorTime.comp ((hX ij.1).prodMk (hX ij.2))

theorem measurableSet_mem_segmentProperTiePairs {Ω I : Type*} [MeasurableSpace Ω] [Countable I] [LT I]
    {X : Ω → I → ℂ} (hX : ∀ i, Measurable (fun p ↦ X p i)) (r : ℝ) (ij : I × I) :
    MeasurableSet {p | ij ∈ segmentProperTiePairs (X p) r} := by
  let f (p : Ω) := segmentPairTime (X p) ij
  have hf : Measurable f := measurable_segmentPairTime hX ij
  let G (i : I) (p : Ω) := dist (X p i) (f p : ℂ)
  have hG (i : I) : Measurable (G i) := (hX i).dist (Complex.continuous_ofReal.measurable.comp hf)
  have hMin : MeasurableSet {p | ∀ i : I, G ij.1 p ≤ G i p} := by
    have he : {p | ∀ i : I, G ij.1 p ≤ G i p} = ⋂ i : I, {p | G ij.1 p ≤ G i p} := by
      ext p
      simp only [mem_ofPred_eq,mem_iInter]
    rw [he]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (hG ij.1) (hG i)
  have hOrder : MeasurableSet ({p : Ω | ij.1 < ij.2}) := by
    by_cases h : ij.1 < ij.2 <;> simp [h]
  exact hOrder.inter ((measurableSet_eq_fun
    (Complex.continuous_re.measurable.comp (hX ij.2)) (Complex.continuous_re.measurable.comp (hX ij.1))).compl.inter
    ((hf measurableSet_Ioo).inter hMin))

set_option maxHeartbeats 9500000 in
theorem bijOn_segmentPairTime {I : Type*} [LinearOrder I] (x : I → ℂ) (r : ℝ)
    (h0 : Injective (fun i ↦ dist (x i) (0 : ℂ))) (hTriple : NoTripleEqualDistanceOnSegment x r) :
    BijOn (segmentPairTime x) (segmentProperTiePairs x r) (nearestTieTimes x ∩ Ioo 0 r) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨i,j⟩ ⟨hij,hRe,hT,hMin⟩
    exact ⟨⟨i,j,hij.ne,hMin,dist_eq_at_realBisectorTime hRe⟩,hT⟩
  · rintro ⟨i,j⟩ ⟨hij,hRe,hT,hMin⟩ ⟨k,l⟩ ⟨hkl,hRe',hT',hMin'⟩ he
    let t := segmentPairTime x (i,j)
    change segmentPairTime x (i,j) = segmentPairTime x (k,l) at he
    have hMin₁ (q : I) : dist (x k) (t : ℂ) ≤ dist (x q) (t : ℂ) := by
      have h : dist (x k) (segmentPairTime x (k,l) : ℂ) ≤ dist (x q) (segmentPairTime x (k,l) : ℂ) := hMin' q
      rwa [← he] at h
    have hEq₀ : dist (x i) (t : ℂ) = dist (x j) (t : ℂ) := dist_eq_at_realBisectorTime hRe
    have hEq₁ : dist (x k) (t : ℂ) = dist (x l) (t : ℂ) := by
      have h : dist (x k) (segmentPairTime x (k,l) : ℂ) = dist (x l) (segmentPairTime x (k,l) : ℂ) :=
        dist_eq_at_realBisectorTime hRe'
      rwa [← he] at h
    have hEqK : dist (x i) (t : ℂ) = dist (x k) (t : ℂ) :=
      le_antisymm (hMin k) (hMin₁ i)
    have hOnly (q : I) (hQ : dist (x i) (t : ℂ) = dist (x q) (t : ℂ)) : q = i ∨ q = j := by
      by_contra! h
      exact hTriple i j q hij.ne h.1.symm h.2.symm t (Ioo_subset_Icc_self hT) hEq₀ hQ
    rcases hOnly k hEqK with hk | hk <;> rcases hOnly l (hEqK.trans hEq₁) with hl | hl
    · exact (hkl.ne (hk.trans hl.symm)).elim
    · exact Prod.ext hk.symm hl.symm
    · exact (hij.not_gt (hk ▸ hl ▸ hkl)).elim
    · exact (hkl.ne (hk.trans hl.symm)).elim
  · rintro t ⟨⟨i,j,hij,hMin,hEq⟩,ht⟩
    have hGive (u v : I) (huv : u < v)
        (he : dist (x u) (t : ℂ) = dist (x v) (t : ℂ))
        (hM : ∀ q, dist (x u) (t : ℂ) ≤ dist (x q) (t : ℂ)) :
        ∃ ij ∈ segmentProperTiePairs x r, segmentPairTime x ij = t := by
      have hRe := re_ne_of_dist_eq_of_dist_zero_ne (fun hz ↦ huv.ne (h0 hz)) he
      have hT : segmentPairTime x (u,v) = t := realBisectorTime_eq_of_dist_eq hRe he
      refine ⟨(u,v),⟨huv,hRe,?_⟩,hT⟩
      rw [hT]
      exact ⟨ht,hM⟩
    rcases lt_or_gt_of_ne hij with h | h
    · exact hGive i j h hEq hMin
    · exact hGive j i h hEq.symm (fun q ↦ hEq ▸ hMin q)

end NHBandPoisson
