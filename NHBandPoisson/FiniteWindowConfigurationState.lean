module

public import NHBandPoisson.IndependentFinitePoissonVariation
public import NHBandPoisson.PoissonWindowCountLimit

/-! An indexed finite configuration in a Borel window has a
measurable padded enumeration of just its points in that window. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson.FinitePlanarPoisson

noncomputable section

variable {J : Type*} [Fintype J]

def selectedIndices (B : Set ℂ) (x : J→ℂ) : Finset J := by
  classical
  exact Finset.univ.filter (fun i ↦ x i∈B)

private theorem mem_selectedIndices (B : Set ℂ) (x : J→ℂ) (i : J) :
    i∈selectedIndices B x ↔ x i∈B := by
  classical
  simp [selectedIndices]

def enumeratedState (s : Finset J) (x : J→ℂ) : State :=
  (Fintype.card s,fun j ↦ if h : j<Fintype.card s
    then x (((Fintype.equivFin s).symm ⟨j,h⟩).val) else 0)

private theorem measurable_enumeratedState (s : Finset J) : Measurable (enumeratedState s) := by
  apply measurable_const.prodMk
  apply measurable_pi_iff.mpr
  intro j
  by_cases h : j<Fintype.card s
  · simpa only [dite_eq_left h] using
      (measurable_pi_apply (((Fintype.equivFin s).symm ⟨j,h⟩).val) :
        Measurable (fun x : J→ℂ ↦ x (((Fintype.equivFin s).symm ⟨j,h⟩).val)))
  · simpa only [dite_eq_right h] using (measurable_const : Measurable fun _ : J→ℂ ↦ (0:ℂ))

/-- A count and padded sequence of exactly the points in the window. -/
def windowState (B : Set ℂ) (x : J→ℂ) : State :=
  enumeratedState (selectedIndices B x) x

theorem measurable_windowState {B : Set ℂ} (hB : MeasurableSet B) :
    Measurable (windowState (J:=J) B) := by
  classical
  have hSel (s : Finset J) : MeasurableSet {x : J→ℂ | selectedIndices B x=s} := by
    have he : {x : J→ℂ | selectedIndices B x=s}=
        ⋂ i : J,{x | x i∈B ↔ i∈s} := by
      ext x
      simp only [mem_ofPred_eq,mem_iInter]
      constructor
      · intro hx i
        rw [← hx,mem_selectedIndices]
      · intro hx
        exact Finset.ext fun i ↦ (mem_selectedIndices B x i).trans (hx i)
    rw [he]
    apply MeasurableSet.iInter
    intro i
    by_cases hi : i∈s
    · rw [show {x : J→ℂ | x i∈B ↔ i∈s}=(fun x : J→ℂ ↦ x i) ⁻¹' B by ext x; simp [hi]]
      exact hB.preimage (measurable_pi_apply i)
    · rw [show {x : J→ℂ | x i∈B ↔ i∈s}=((fun x : J→ℂ ↦ x i) ⁻¹' B)ᶜ by ext x; simp [hi]]
      exact (hB.preimage (measurable_pi_apply i)).compl
  intro S hS
  have he : (windowState (J:=J) B) ⁻¹' S=
      ⋃ s : Finset J,({x : J→ℂ | selectedIndices B x=s}∩(enumeratedState s ⁻¹' S)) := by
    ext x
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_ofPred_eq]
    constructor
    · intro hx
      exact ⟨selectedIndices B x,rfl,hx⟩
    · rintro ⟨s,hs,hx⟩
      simpa only [windowState,hs] using hx
  rw [he]
  exact MeasurableSet.iUnion fun s ↦ (hSel s).inter ((measurable_enumeratedState s) hS)

theorem padState_windowState (B : Set ℂ) (x : J→ℂ) : padState (windowState B x)=windowState B x := by
  unfold windowState
  let s := selectedIndices B x
  apply Prod.ext
  · rfl
  · funext j
    change (if j<Fintype.card s then (enumeratedState s x).2 j else 0)=(enumeratedState s x).2 j
    by_cases h : j<Fintype.card s
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      change 0=(if hj : j<Fintype.card s then x (((Fintype.equivFin s).symm ⟨j,hj⟩).val) else 0)
      rw [dite_eq_right h]

theorem windowState_count (B : Set ℂ) (x : J→ℂ) :
    (windowState B x).1=finitePointWindowCount x B := by
  change Fintype.card (selectedIndices B x)=_
  rw [Fintype.card_coe]
  rfl

theorem measure_configuration_windowState (B : Set ℂ) (x : J→ℂ) :
    (configuration (windowState B x)).measure=∑ i∈selectedIndices B x,Measure.dirac (x i) := by
  let s := selectedIndices B x
  rw [measure_configuration]
  change (∑ i∈Finset.range (Fintype.card s),Measure.dirac ((enumeratedState s x).2 i))=_
  rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ Measure.dirac ((enumeratedState s x).2 j))]
  calc
    _=∑ i : Fin (Fintype.card s),Measure.dirac (x (((Fintype.equivFin s).symm i).val)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [enumeratedState,dite_eq_left i.isLt]
    _=∑ i : s,Measure.dirac (x i.val) := (Fintype.equivFin s).symm.sum_comp (fun i : s ↦ Measure.dirac (x i.val))
    _=_ := Finset.sum_coe_sort s (fun i : J ↦ Measure.dirac (x i))

theorem measure_configuration_windowState_eq_restrict (B : Set ℂ) (hB : MeasurableSet B) (x : J→ℂ) :
    (configuration (windowState B x)).measure=(PlanarVagueMeasure.ofFinite x).measure.restrict B := by
  classical
  apply Measure.ext
  intro S hS
  rw [measure_configuration_windowState,Measure.finsetSum_apply _ _ S,Measure.restrict_apply hS]
  change _=(∑ i,Measure.dirac (x i)) (S∩B)
  rw [Measure.finsetSum_apply _ _ (S∩B)]
  simp_rw [Measure.dirac_apply' _ hS,Measure.dirac_apply' _ (hS.inter hB)]
  unfold selectedIndices
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : x j∈B <;> by_cases hs : x j∈S <;> simp [h,hs]

end

end NHBandPoisson.FinitePlanarPoisson
