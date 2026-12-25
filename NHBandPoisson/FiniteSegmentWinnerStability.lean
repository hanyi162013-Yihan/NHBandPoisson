module

public import NHBandPoisson.FiniteNearestTieTimes
public import Mathlib.Topology.Maps.Proper.Basic

/-! A label that can attain a finite nearest-point minimum on a
compact segment is stable under perturbation when every winning label
has a strict witness. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

def segmentWinnerLabels {I : Type*} (x : I → ℂ) (r : ℝ) : Set I :=
  {i | ∃ t ∈ Icc 0 r, ∀ j : I, dist (x i) (t : ℂ) ≤ dist (x j) (t : ℂ)}

theorem isClosed_exists_mem_Icc_of_isClosed {X : Type*} [TopologicalSpace X] {a b : ℝ}
    {S : Set (X × ℝ)} (hS : IsClosed S) :
    IsClosed {x : X | ∃ t ∈ Icc a b, (x,t) ∈ S} := by
  let J := Icc a b
  have : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  let f (p : X × J) := (p.1,(p.2 : ℝ))
  have hf : Continuous f := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hEq : {x : X | ∃ t ∈ Icc a b, (x,t) ∈ S} = Prod.fst '' (f ⁻¹' S) := by
    ext x
    constructor
    · rintro ⟨t,ht,h⟩
      exact ⟨(x,⟨t,ht⟩),h,rfl⟩
    · rintro ⟨⟨_,t⟩,ht,rfl⟩
      exact ⟨t.val,t.property,ht⟩
  rw [hEq]
  exact isClosedMap_fst_of_compactSpace _ (hS.preimage hf)

theorem isClosed_mem_segmentWinnerLabels {I : Type*} (r : ℝ) (i : I) :
    IsClosed {x : I → ℂ | i ∈ segmentWinnerLabels x r} := by
  let S : Set ((I → ℂ) × ℝ) :=
    ⋂ j : I, {p | dist (p.1 i) (p.2 : ℂ) ≤ dist (p.1 j) (p.2 : ℂ)}
  have hDist (j : I) : Continuous (fun p : (I → ℂ) × ℝ ↦ dist (p.1 j) (p.2 : ℂ)) :=
    ((continuous_apply j).comp continuous_fst).dist (Complex.continuous_ofReal.comp continuous_snd)
  have hS : IsClosed S := isClosed_iInter fun j ↦ isClosed_le (hDist i) (hDist j)
  have hEq : {x : I → ℂ | i ∈ segmentWinnerLabels x r} = {x | ∃ t ∈ Icc 0 r, (x,t) ∈ S} := by
    ext x
    simp only [segmentWinnerLabels, mem_ofPred_eq, S, mem_iInter]
  rw [hEq]
  exact isClosed_exists_mem_Icc_of_isClosed hS

theorem eventually_eq_segmentWinnerLabels_of_tendsto {A I : Type*} [Finite I]
    (r : ℝ) {F : A → I → ℂ} {x : I → ℂ} {l : Filter A} (h : Tendsto F l (𝓝 x))
    (hStrict : ∀ i ∈ segmentWinnerLabels x r, ∃ t ∈ Icc 0 r, strictNearestAt x i t) :
    ∀ᶠ a in l, segmentWinnerLabels (F a) r = segmentWinnerLabels x r := by
  suffices hAll : ∀ᶠ a in l, ∀ i, i ∈ segmentWinnerLabels (F a) r ↔ i ∈ segmentWinnerLabels x r
    from hAll.mono (fun _ h ↦ Set.ext h)
  apply eventually_all.mpr
  intro i
  by_cases hi : i ∈ segmentWinnerLabels x r
  · obtain ⟨t,ht,hTi⟩ := hStrict i hi
    have hc (j : I) : Tendsto (fun a ↦ dist (F a j) (t : ℂ)) l (𝓝 (dist (x j) (t : ℂ))) :=
      (tendsto_pi_nhds.mp h j).dist tendsto_const_nhds
    have hAll : ∀ᶠ a in l, ∀ j : I, dist (F a i) (t : ℂ) ≤ dist (F a j) (t : ℂ) := by
      apply eventually_all.mpr
      intro j
      by_cases hj : j = i
      · subst j
        exact Eventually.of_forall fun _ ↦ le_rfl
      · exact ((hc i).eventually_lt (hc j) (hTi j hj)).mono fun _ h ↦ h.le
    exact hAll.mono (fun _ h ↦ ⟨fun _ ↦ hi, fun _ ↦ ⟨t,ht,h⟩⟩)
  · have hNo := h.eventually ((isClosed_mem_segmentWinnerLabels r i).isOpen_compl.mem_nhds hi)
    exact hNo.mono (fun _ hn ↦ ⟨fun hp ↦ (hn hp).elim, fun hp ↦ (hi hp).elim⟩)

end NHBandPoisson
