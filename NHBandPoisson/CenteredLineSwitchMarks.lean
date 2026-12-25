module

public import NHBandPoisson.PoissonAffineCenteredSwitchLaw
public import NHBandPoisson.LineProperTieTimes

/-! The centered nearest-switch marks along the whole real line
translate by shifting their time coordinate alone. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

set_option synthInstance.maxSize 1024

def centeredLineSwitchMarks {I : Type*} (x : I → ℂ) : Set SegmentSwitchMark :=
  {p | ∃ i j : I, (x i).re < (x j).re ∧
    (∀ k, dist (x i) (p.1:ℂ) ≤ dist (x k) (p.1:ℂ)) ∧
    dist (x i) (p.1:ℂ) = dist (x j) (p.1:ℂ) ∧ p.2 = (x i-(p.1:ℂ),x j-(p.1:ℂ))}

theorem centeredLineSwitchMarks_eq_image {I : Type*} (x : I → ℂ) :
    centeredLineSwitchMarks x =
      (centeredSegmentSwitchMark ∘ segmentPairMark x x) '' directedLineSwitchPairs x := by
  ext p
  constructor
  · rintro ⟨i,j,hRe,hMin,hEq,hMark⟩
    have hT : segmentPairTime x (i,j) = p.1 := realBisectorTime_eq_of_dist_eq hRe.ne' hEq
    refine ⟨(i,j),⟨hRe,hT.symm ▸ hMin⟩,Prod.ext hT ?_⟩
    change (x i-((segmentPairTime x (i,j)):ℂ),x j-((segmentPairTime x (i,j)):ℂ)) = p.2
    rw [hT,hMark]
  · rintro ⟨⟨i,j⟩,⟨hRe,hMin⟩,rfl⟩
    exact ⟨i,j,hRe,hMin,dist_eq_at_realBisectorTime hRe.ne',rfl⟩

theorem centeredLineSwitchMarks_comp_equiv {I J : Type*} (x : I → ℂ) (e : J ≃ I) :
    centeredLineSwitchMarks (x ∘ e) = centeredLineSwitchMarks x := by
  ext p
  constructor
  · rintro ⟨i,j,hRe,hMin,hEq,hMark⟩
    refine ⟨e i,e j,hRe,fun k ↦ ?_,hEq,hMark⟩
    obtain ⟨l,rfl⟩ := e.surjective k
    exact hMin l
  · rintro ⟨i,j,hRe,hMin,hEq,hMark⟩
    obtain ⟨u,rfl⟩ := e.surjective i
    obtain ⟨v,rfl⟩ := e.surjective j
    exact ⟨u,v,hRe,fun k ↦ hMin (e k),hEq,hMark⟩

def translateCenteredSwitchMark (a : ℝ) (p : SegmentSwitchMark) : SegmentSwitchMark :=
  (p.1-a,p.2)

theorem continuous_translateCenteredSwitchMark (a : ℝ) : Continuous (translateCenteredSwitchMark a) := by
  unfold translateCenteredSwitchMark
  fun_prop

theorem injective_translateCenteredSwitchMark (a : ℝ) : Injective (translateCenteredSwitchMark a) := by
  intro p q he
  change (p.1-a,p.2) = (q.1-a,q.2) at he
  have hTime := congrArg (fun w : SegmentSwitchMark ↦ w.1) he
  have hPair := congrArg (fun w : SegmentSwitchMark ↦ w.2) he
  exact Prod.ext (sub_left_inj.mp hTime) hPair

theorem translateCenteredSwitchMark_mem_iff {I : Type*} (x : I → ℂ) (a : ℝ) (p : SegmentSwitchMark) :
    translateCenteredSwitchMark a p ∈ centeredLineSwitchMarks (fun j ↦ x j-(a:ℂ)) ↔
      p ∈ centeredLineSwitchMarks x := by
  have hD (j : I) : dist (x j-(a:ℂ)) ((p.1-a:ℝ):ℂ) = dist (x j) (p.1:ℂ) := by
    rw [dist_eq_norm,dist_eq_norm,Complex.ofReal_sub]
    congr 1
    ring
  have hShift (j : I) : x j-(a:ℂ)-((p.1-a:ℝ):ℂ) = x j-(p.1:ℂ) := by
    rw [Complex.ofReal_sub]
    ring
  simp only [translateCenteredSwitchMark,centeredLineSwitchMarks,mem_ofPred_eq,Complex.sub_re,
    Complex.ofReal_re,sub_lt_sub_iff_right,hD,hShift]

theorem centeredLineSwitchMarks_translate {I : Type*} (x : I → ℂ) (a : ℝ) :
    centeredLineSwitchMarks (fun j ↦ x j-(a:ℂ)) =
      translateCenteredSwitchMark a '' centeredLineSwitchMarks x := by
  ext p
  constructor
  · intro hp
    let q : SegmentSwitchMark := (p.1+a,p.2)
    have he : translateCenteredSwitchMark a q = p := Prod.ext (add_sub_cancel_right _ _) rfl
    exact ⟨q,(translateCenteredSwitchMark_mem_iff x a q).mp (he.symm ▸ hp),he⟩
  · rintro ⟨q,hq,rfl⟩
    exact (translateCenteredSwitchMark_mem_iff x a q).mpr hq

theorem centeredLineSwitchMarks_inter_time_Ioo {I : Type*} (x : I → ℂ) (r : ℝ) :
    centeredLineSwitchMarks x ∩ Prod.fst ⁻¹' Ioo 0 r =
      centeredSegmentSwitchMark '' directedSegmentSwitchMarks x x r := by
  ext p
  constructor
  · rintro ⟨⟨i,j,hRe,hMin,hEq,hMark⟩,hT⟩
    refine ⟨(p.1,x i,x j),⟨i,j,hRe,hT,hMin,hEq,rfl⟩,Prod.ext rfl ?_⟩
    exact hMark.symm
  · rintro ⟨q,⟨i,j,hRe,hT,hMin,hEq,hMark⟩,rfl⟩
    refine ⟨⟨i,j,hRe,hMin,hEq,?_⟩,hT⟩
    change (q.2.1-(q.1:ℂ),q.2.2-(q.1:ℂ)) = _
    rw [hMark]
    rfl

end NHBandPoisson
