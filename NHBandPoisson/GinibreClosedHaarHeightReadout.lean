module

public import NHBandPoisson.GinibreClosedHeightReadout
public import NHBandPoisson.GinibreHaarFreeIncrements

/-! Product Haar heights disintegrate exactly into one Haar height and
the closed increment fiber. -/

@[expose] public section

open MeasureTheory

namespace NHBandPoisson

variable {G : Type*} [Group G] {l : ℕ}

/-- The cyclic increments of a height field, including its closing edge. -/
def ginibreCyclicHeightIncrements (Y : Fin (l+1) → G) : Fin (l+1) → G :=
  fun i ↦ (Y i)⁻¹*Y (finRotate (l+1) i)

private theorem ginibreClosedHeightReadout_path (Y : Fin (l+1) → G) :
    ginibreClosedHeightReadout (Y 0)
      (ginibreClosedIncrements (fun i ↦ (Y i.castSucc)⁻¹*Y i.succ))=Y := by
  funext i
  induction i using Fin.induction with
  | zero => simp
  | succ j ih =>
    have hr : finRotate (l+1) j.castSucc=j.succ := by
      apply Fin.ext
      rw [finRotate_apply,Fin.val_add,Fin.val_one']
      have hl : 1<l+1 := by have := j.isLt; omega
      rw [Nat.mod_eq_of_lt hl]
      exact Nat.mod_eq_of_lt (by have := j.isLt; exact Nat.succ_lt_succ this)
    have h := ginibreClosedHeightReadout_rotate (Y 0)
      (ginibreClosedIncrements (fun i ↦ (Y i.castSucc)⁻¹*Y i.succ))
      (ginibreOrderedFinProduct_closedIncrements _) j.castSucc
    rw [hr,ih,ginibreClosedIncrements,Fin.snoc_castSucc,mul_inv_cancel_left] at h
    exact h

theorem ginibreCyclicHeightIncrements_readout (a : G) (x : Fin (l+1) → G)
    (hx : ginibreOrderedFinProduct x=1) :
    ginibreCyclicHeightIncrements (ginibreClosedHeightReadout a x)=x := by
  funext i
  unfold ginibreCyclicHeightIncrements
  rw [ginibreClosedHeightReadout_rotate a x hx i,inv_mul_cancel_left]

private theorem ginibreCyclicHeightIncrements_eq_closedIncrements (Y : Fin (l+1)→G) :
    ginibreCyclicHeightIncrements Y=ginibreClosedIncrements (fun i : Fin l ↦ (Y i.castSucc)⁻¹*Y i.succ) := by
  let y := ginibreClosedIncrements (fun i : Fin l ↦ (Y i.castSucc)⁻¹*Y i.succ)
  have hy : ginibreOrderedFinProduct y=1 := ginibreOrderedFinProduct_closedIncrements _
  calc
    _ = ginibreCyclicHeightIncrements (ginibreClosedHeightReadout (Y 0) y) :=
      congrArg ginibreCyclicHeightIncrements (ginibreClosedHeightReadout_path Y).symm
    _ = _ := ginibreCyclicHeightIncrements_readout _ _ hy

theorem ginibreOrderedFinProduct_cyclicHeightIncrements (Y : Fin (l+1)→G) :
    ginibreOrderedFinProduct (ginibreCyclicHeightIncrements Y)=1 := by
  rw [ginibreCyclicHeightIncrements_eq_closedIncrements,ginibreOrderedFinProduct_closedIncrements]

theorem ginibreClosedHeightReadout_cyclicHeightIncrements (Y : Fin (l+1)→G) :
    ginibreClosedHeightReadout (Y 0) (ginibreCyclicHeightIncrements Y)=Y := by
  rw [ginibreCyclicHeightIncrements_eq_closedIncrements]
  exact ginibreClosedHeightReadout_path Y

theorem continuous_ginibreOrderedFinProduct [TopologicalSpace G] [ContinuousMul G] (n : ℕ) :
    Continuous (@ginibreOrderedFinProduct G _ n) := by
  induction n with
  | zero =>
    have h : (@ginibreOrderedFinProduct G _ 0)=(fun _ ↦ 1) := funext ginibreOrderedFinProduct_zero
    rw [h]
    exact continuous_const
  | succ n ih =>
    have h : (@ginibreOrderedFinProduct G _ (n+1))=(fun x ↦
        x 0*ginibreOrderedFinProduct (fun i : Fin n ↦ x i.succ)) :=
      funext ginibreOrderedFinProduct_succ
    rw [h]
    exact (continuous_apply 0).mul (ih.comp (continuous_pi (fun i ↦ continuous_apply i.succ)))

theorem continuous_ginibreClosedHeightReadout [TopologicalSpace G] [ContinuousMul G] (l : ℕ) :
    Continuous (fun p : G × (Fin (l+1) → G) ↦ ginibreClosedHeightReadout p.1 p.2) := by
  refine continuous_pi fun i ↦ continuous_fst.mul ((continuous_ginibreOrderedFinProduct i.val).comp ?_)
  exact continuous_pi fun j ↦ (continuous_apply (Fin.castLE i.isLt.le j)).comp continuous_snd

variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

theorem measurable_ginibreCyclicHeightIncrements :
    Measurable (@ginibreCyclicHeightIncrements G _ l) := by
  exact measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).inv.mul
    (measurable_pi_apply (finRotate (l+1) i))

theorem measurePreserving_ginibreClosedHaarHeightReadout (μ : Measure G)
    [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ] (l : ℕ) :
    MeasurePreserving (fun p : G × (Fin l → G) ↦
      ginibreClosedHeightReadout p.1 (ginibreClosedIncrements p.2))
      (μ.prod (Measure.pi (fun _ : Fin l ↦ μ))) (Measure.pi (fun _ : Fin (l+1) ↦ μ)) := by
  let ν := Measure.pi (fun _ : Fin (l+1) ↦ μ)
  let ζ := μ.prod (Measure.pi (fun _ : Fin l ↦ μ))
  let A (p : G × (Fin l → G)) := ginibreClosedHeightReadout p.1 (ginibreClosedIncrements p.2)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (l+1) ↦ G) 0
  have he : MeasurePreserving e ν ζ := measurePreserving_piFinSuccAbove _ _
  have hp : MeasurePreserving (e ∘ ginibrePathIncrements (G:=G) l) ν ζ :=
    he.comp (measurePreserving_ginibrePathIncrements μ l)
  have hA : Measurable A := (measurable_ginibreClosedHeightReadout l).comp
    (measurable_fst.prodMk ((measurable_ginibreClosedIncrements l).comp measurable_snd))
  refine ⟨hA,?_⟩
  change Measure.map A ζ=ν
  rw [← hp.map_eq,Measure.map_map hA hp.measurable]
  have hEq : A ∘ (⇑e ∘ ginibrePathIncrements (G:=G) l)=id := by
    funext Y
    change ginibreClosedHeightReadout (ginibrePathIncrements l Y 0)
      (ginibreClosedIncrements (fun i ↦ ginibrePathIncrements l Y ((0:Fin (l+1)).succAbove i)))=Y
    simp only [Fin.succAbove_zero,ginibrePathIncrements_zero,ginibrePathIncrements_succ]
    exact ginibreClosedHeightReadout_path Y
  rw [hEq,Measure.map_id]

theorem measurePreserving_ginibreClosedHeightReadout_from_closedHaar (μ : Measure G)
    [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ] (l : ℕ) :
    let ν := Measure.pi (fun _ : Fin l ↦ μ)
    let μH := ν.map ginibreClosedIncrements
    MeasurePreserving (fun p : G × (Fin (l+1)→G) ↦ ginibreClosedHeightReadout p.1 p.2)
      (μ.prod μH) (Measure.pi (fun _ : Fin (l+1) ↦ μ)) := by
  intro ν μH
  let T (p : G × (Fin (l+1)→G)) := ginibreClosedHeightReadout p.1 p.2
  let U := @ginibreClosedIncrements G _ l
  have hT : Measurable T := measurable_ginibreClosedHeightReadout l
  have hU : Measurable U := measurable_ginibreClosedIncrements l
  have hMap : (μ.prod ν).map (Prod.map id U)=μ.prod μH := by
    rw [← Measure.map_prod_map μ ν measurable_id hU,Measure.map_id]
  refine ⟨hT,?_⟩
  rw [← hMap,Measure.map_map hT (measurable_id.prodMap hU)]
  exact (measurePreserving_ginibreClosedHaarHeightReadout μ l).map_eq

theorem measurePreserving_ginibreClosedHeightReadout_prod_reorder
    (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ] (l : ℕ)
    {X : Type*} [MeasurableSpace X] (η : Measure X) [SFinite η] :
    let μH := (Measure.pi (fun _ : Fin l ↦ μ)).map ginibreClosedIncrements
    MeasurePreserving (fun p : G×(X×(Fin (l+1)→G)) ↦
      (p.2.1,ginibreClosedHeightReadout p.1 p.2.2))
      (μ.prod (η.prod μH)) (η.prod (Measure.pi (fun _ : Fin (l+1) ↦ μ))) := by
  intro μH
  have hU : Measurable (@ginibreClosedIncrements G _ l) := measurable_ginibreClosedIncrements l
  let _ : IsProbabilityMeasure μH := (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  let h₁ := Measure.measurePreserving_swap (μ:=μ) (ν:=η.prod μH)
  let h₂ := measurePreserving_prodAssoc η μH μ
  let h₃ := (MeasurePreserving.id η).prod (Measure.measurePreserving_swap (μ:=μH) (ν:=μ))
  let h₄ := (MeasurePreserving.id η).prod (measurePreserving_ginibreClosedHeightReadout_from_closedHaar μ l)
  exact h₄.comp (h₃.comp (h₂.comp h₁))

end NHBandPoisson
