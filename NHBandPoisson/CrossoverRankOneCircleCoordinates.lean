module

public import NHBandPoisson.CumulativeIncrements
public import NHBandPoisson.GinibreRankOneUnitaryCircle

/-! The pinned angular differences of independent Haar phases
are independent Haar phases. The initial phase is independent of
these free differences. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "A" => AddCircle (2*Real.pi)
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "V" => A × (Fin l → A)

def crossoverRankOneFreeCircleArray (v : Fin l → A) : J → A :=
  Fin.snoc v (-∑ i,v i)

theorem sum_crossoverRankOneFreeCircleArray (v : Fin l → A) :
    (∑ i, crossoverRankOneFreeCircleArray v i)=0 := by
  simp only [crossoverRankOneFreeCircleArray,Fin.sum_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last,add_neg_cancel]

def crossoverRankOneCircleCoordinates : (J → A) ≃+ V where
  toFun u := (u 0,fun i ↦ u i.succ-u i.castSucc)
  invFun z := fun i ↦ z.1+cyclicPrefixValues (crossoverRankOneFreeCircleArray z.2) i
  left_inv u := by
    let v (i : Fin l) := u i.succ-u i.castSucc
    let F (i : J) := u 0+cyclicPrefixValues (crossoverRankOneFreeCircleArray v) i
    change F=u
    ext i
    refine Fin.induction ?_ (fun i hi ↦ ?_) i
    · simp [F,cyclicPrefixValues]
    · have hRot : finRotate (l+1) i.castSucc=i.succ := finRotate_of_lt i.isLt
      have h := cyclicPrefixValues_difference (crossoverRankOneFreeCircleArray v)
        (sum_crossoverRankOneFreeCircleArray v) i.castSucc
      rw [hRot] at h
      change F i.succ=u i.succ
      have hF : F i.succ-F i.castSucc=v i := by unfold F; simpa only [add_sub_add_left_eq_sub,crossoverRankOneFreeCircleArray,Fin.snoc_castSucc] using h
      rw [hi] at hF
      unfold v at hF
      exact sub_left_injective hF
  right_inv z := by
    apply Prod.ext
    · simp [cyclicPrefixValues]
    · funext i
      have hRot : finRotate (l+1) i.castSucc=i.succ := finRotate_of_lt i.isLt
      have h := cyclicPrefixValues_difference (crossoverRankOneFreeCircleArray z.2)
        (sum_crossoverRankOneFreeCircleArray z.2) i.castSucc
      rw [hRot] at h
      change z.1+cyclicPrefixValues (crossoverRankOneFreeCircleArray z.2) i.succ-
        (z.1+cyclicPrefixValues (crossoverRankOneFreeCircleArray z.2) i.castSucc)=z.2 i
      simpa only [add_sub_add_left_eq_sub,crossoverRankOneFreeCircleArray,Fin.snoc_castSucc] using h
  map_add' u v := by
    apply Prod.ext
    · rfl
    · funext i
      change (u i.succ+v i.succ)-(u i.castSucc+v i.castSucc) =
        (u i.succ-u i.castSucc)+(v i.succ-v i.castSucc)
      abel

theorem continuous_crossoverRankOneCircleCoordinates :
    Continuous (crossoverRankOneCircleCoordinates (l:=l)) :=
  (continuous_apply 0).prodMk (continuous_pi fun i : Fin l ↦
    (continuous_apply i.succ).sub (continuous_apply i.castSucc))

theorem continuous_crossoverRankOneCircleCoordinates_symm :
    Continuous (crossoverRankOneCircleCoordinates (l:=l)).symm := by
  refine continuous_pi fun i ↦ ?_
  change Continuous (fun z : V ↦ z.1+cyclicPrefixValues (crossoverRankOneFreeCircleArray z.2) i)
  apply continuous_fst.add
  have h (j : J) : Continuous (fun z : V ↦ crossoverRankOneFreeCircleArray z.2 j) := by
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp only [crossoverRankOneFreeCircleArray,Fin.snoc_last]
      exact (continuous_finsetSum _ fun k _ ↦ (continuous_apply k).comp continuous_snd).neg
    · simp only [crossoverRankOneFreeCircleArray,Fin.snoc_castSucc]
      exact (continuous_apply k).comp continuous_snd
  unfold cyclicPrefixValues
  apply continuous_finsetSum
  intro j _
  by_cases hj : j<l+1
  · simp only [dite_eq_left hj]
    exact h ⟨j,hj⟩
  · simp only [dite_eq_right hj]
    exact continuous_const

private theorem eq_addProbabilityMeasure_of_left_right_invariance {G : Type*} [AddGroup G]
    [MeasurableSpace G] [MeasurableAdd₂ G] (μ ν : Measure G)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsAddLeftInvariant μ] [IsAddRightInvariant ν] : μ=ν := by
  ext S hS
  let E := (fun x : G × G ↦ x.2+x.1) ⁻¹' S
  have hE : MeasurableSet E := (measurable_snd.add measurable_fst) hS
  have hL (x : G) : ν (Prod.mk x ⁻¹' E)=ν S :=
    (measurePreserving_add_right ν x).measure_preimage hS.nullMeasurableSet
  have hR (x : G) : μ ((fun y ↦ (y,x)) ⁻¹' E)=μ S :=
    (measurePreserving_add_left μ x).measure_preimage hS.nullMeasurableSet
  calc
    μ S = (μ.prod ν) E := by
      rw [Measure.prod_apply_symm hE]
      simp_rw [hR,lintegral_const,measure_univ,mul_one]
    _ = ν S := by
      rw [Measure.prod_apply hE]
      simp_rw [hL,lintegral_const,measure_univ,mul_one]

theorem measurePreserving_crossoverRankOneCircleCoordinates :
    MeasurePreserving (crossoverRankOneCircleCoordinates (l:=l))
      (Measure.pi (fun _ : J ↦ (AddCircle.haarAddCircle : Measure A)))
      ((AddCircle.haarAddCircle : Measure A).prod (Measure.pi (fun _ : Fin l ↦ AddCircle.haarAddCircle))) := by
  let H : Measure A := AddCircle.haarAddCircle
  let e := crossoverRankOneCircleCoordinates (l:=l)
  let μ := Measure.pi (fun _ : J ↦ H)
  let ν := H.prod (Measure.pi (fun _ : Fin l ↦ H))
  let mapped := μ.map e
  have he : Measurable e := continuous_crossoverRankOneCircleCoordinates.measurable
  let : IsProbabilityMeasure mapped := (Measure.isProbabilityMeasure_map_iff he.aemeasurable).mpr
    (by unfold μ H; infer_instance)
  let : IsAddLeftInvariant mapped := by
    constructor
    intro v
    let u := e.symm v
    have hu : e u=v := e.apply_symm_apply v
    unfold mapped
    have hv : Measurable (fun x : V ↦ v+x) := measurable_const_add v
    rw [Measure.map_map hv he]
    have hEq : ((v+·) ∘ e)=e ∘ (u+·) := by
      funext x
      change v+e x=e (u+x)
      rw [map_add,hu]
    have hU : Measurable (fun x : J → A ↦ u+x) := measurable_const_add u
    rw [hEq,← Measure.map_map he hU]
    have hInvariant : IsAddLeftInvariant μ := by unfold μ H; infer_instance
    rw [map_add_left_eq_self]
  exact ⟨he,eq_addProbabilityMeasure_of_left_right_invariance mapped ν⟩

end NHBandPoisson
