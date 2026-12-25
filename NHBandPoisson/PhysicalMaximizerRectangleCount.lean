module

public import NHBandPoisson.PhysicalMaximizerConditionedWeakLaw
public import NHBandPoisson.BlockLocationBoundaryStrips
public import NHBandPoisson.BarycenterObservationRectangles

/-! A maximizer count agrees with its barycenter count unless a
barycenter falls in a narrow location boundary strip. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped Classical Matrix

namespace NHBandPoisson

open FiniteBorelObservation

variable {W L : ℕ}

def periodicMaximizerCount (s : ℝ) (z : ℂ) (B : Set ℂ) (D : Set OrientedBarycenterPoint)
    (A : BandMatrix W L) : ℕ :=
  let J := Finset.univ.filter (fun i ↦ (periodicBarycenterAtoms s z A i).2.1∈B)
  atomCount J (periodicMaximizerAtoms s z A) D

theorem measurable_periodicMaximizerCount (s : ℝ) (z : ℂ)
    {B : Set ℂ} (hB : MeasurableSet B) {D : Set OrientedBarycenterPoint} (hD : MeasurableSet D) :
    Measurable (periodicMaximizerCount (W:=W) (L:=L) s z B D) := by
  unfold periodicMaximizerCount atomCount
  simp only [Finset.filter_filter,Finset.card_filter]
  apply Finset.measurable_fun_sum
  intro i _
  have hX := (measurable_pi_apply i).comp (measurable_periodicMaximizerAtoms (W:=W) (L:=L) s z)
  have hY := (measurable_pi_apply i).comp (measurable_periodicBarycenterAtoms (W:=W) (L:=L) s z)
  exact measurable_const.ite ((((measurable_fst.comp measurable_snd).comp hY) hB).inter (hX hD)) measurable_const

theorem periodicMaximizerRectangleCount_eq_of_no_boundary_marks
    (hL : 0<L) (s : ℝ) (z : ℂ) (B S : Set ℂ) (T : Set ℝ) (b : Bool) (A : BandMatrix W L)
    (hSep : A.charpoly.Separable) (hSep' : Aᴴ.charpoly.Separable)
    {d r : ℝ} (hNear : d<r)
    (hGood : periodicEigenvectorMaximizersAgree ((fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B) d A)
    (hStrip : periodicBarycenterCount s z B (barycenterRectangle b univ (thickening r (frontier T))) A=0) :
    periodicMaximizerCount s z B (barycenterRectangle b S T) A=
      periodicBarycenterCount s z B (barycenterRectangle b S T) A := by
  let J := Finset.univ.filter (fun i ↦ (periodicBarycenterAtoms s z A i).2.1∈B)
  let x := periodicMaximizerAtoms s z A
  let y := periodicBarycenterAtoms s z A
  let D := barycenterRectangle b S T
  change (J.filter (fun i ↦ x i∈D)).card=(J.filter (fun i ↦ y i∈D)).card
  congr 1
  ext j
  simp only [Finset.mem_filter]
  by_cases hj : j∈J
  · simp only [hj,true_and]
    have hxTag : (x j).1=j.1 := by rcases j with ⟨b',i⟩; cases b' <;> rfl
    have hyTag : (y j).1=j.1 := by rcases j with ⟨b',i⟩; cases b' <;> rfl
    have hSpec : (x j).2.1=(y j).2.1 := by rcases j with ⟨b',i⟩; cases b' <;> rfl
    by_cases hb : j.1=b
    · have hY : (y j).2.2∉thickening r (frontier T) := by
        intro ht
        let G := barycenterRectangle b univ (thickening r (frontier T))
        have hj' : j∈J.filter (fun i ↦ y i∈G) := by
          apply Finset.mem_filter.mpr
          refine ⟨hj,?_⟩
          simp [G,barycenterRectangle,hyTag,hb,ht]
        have hNZ := (Finset.card_pos.mpr ⟨j,hj'⟩).ne'
        exact hNZ hStrip
      have hIn : (y j).2.1∈B := (Finset.mem_filter.mp hj).2
      have hh := abs_periodicMaximizerAtoms_sub_barycenter_le hL s z B A hSep hSep' hGood j hIn
      have hd : dist (y j).2.2 (x j).2.2<r := by
        rw [Real.dist_eq,abs_sub_comm]
        exact hh.trans_lt hNear
      have he := mem_iff_of_dist_lt_of_notMem_frontierStrip hd hY
      simp [D,barycenterRectangle,hxTag,hyTag,hSpec,hb,he]
    · simp [D,barycenterRectangle,hxTag,hyTag,hb]
  · simp [hj]

theorem boundedWindowBarycenterPoissonLaw_real_rectangleCount_nonzero_le
    {B : Set ℂ} (hBb : Bornology.IsBounded B) (b : Bool) (S : Set ℂ) {T : Set ℝ} (hT : MeasurableSet T) :
    (boundedWindowBarycenterPoissonSampleLaw B hBb:Measure (PoissonIIDSample (ℂ×ℝ))).real
      {p | barycenterPoissonCount (barycenterRectangle b S T) p≠0}≤volume.real B*uniformBlockLocationLaw.real T := by
  refine (measureReal_mono (s₂:=poissonIIDHits (Prod.snd ⁻¹' T : Set (ℂ×ℝ))) ?_).trans
    (boundedWindowBarycenterPoissonSampleLaw_real_locationHits_le hBb hT)
  intro p hp
  change ((Finset.univ : Finset (Bool×Fin p.1)).filter
    (fun i ↦ (i.1,p.2 i.2.val)∈barycenterRectangle b S T)).card≠0 at hp
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hp)
  exact ⟨j.2.val,j.2.isLt,((Finset.mem_filter.mp hj).2).2.2⟩

end NHBandPoisson
