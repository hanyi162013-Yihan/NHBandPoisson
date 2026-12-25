module

public import NHBandPoisson.CrossoverRankOneCircleCoordinates
public import NHBandPoisson.CrossoverRankOneAdmissibleWindings

/-! A Haar circle coordinate has constant density on its
principal interval. Closing the last bond gives the disjoint
winding sectors in free real coordinates. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "T" => (2*Real.pi)
local notation "A" => AddCircle T
local instance : Fact (0<T) := ⟨by positivity⟩

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "V" => Fin l → ℝ
local notation "I" => Ioc (-Real.pi) Real.pi

def crossoverRankOnePrincipalAngle (x : A) : ℝ := (AddCircle.equivIoc T (-Real.pi) x).val

theorem measurable_crossoverRankOnePrincipalAngle : Measurable crossoverRankOnePrincipalAngle :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc T (-Real.pi)).measurable

theorem crossoverRankOnePrincipalAngle_mem (x : A) : crossoverRankOnePrincipalAngle x∈I := by
  have h := (AddCircle.equivIoc T (-Real.pi) x).property
  exact ⟨h.1,h.2.trans_eq (by ring)⟩

theorem coe_crossoverRankOnePrincipalAngle (x : A) : (crossoverRankOnePrincipalAngle x:A)=x :=
  (AddCircle.equivIoc T (-Real.pi)).symm_apply_apply x

theorem crossoverRankOnePrincipalAngle_coe {x : ℝ} (hx : x∈I) :
    crossoverRankOnePrincipalAngle (x:A)=x := by
  have h : x∈Ioc (-Real.pi) (-Real.pi+T) := by
    rwa [show -Real.pi+T=Real.pi by ring]
  unfold crossoverRankOnePrincipalAngle
  rw [AddCircle.equivIoc_coe_eq h]

theorem map_crossoverRankOnePrincipalAngle_haar :
    (AddCircle.haarAddCircle : Measure A).map crossoverRankOnePrincipalAngle =
      (ENNReal.ofReal T)⁻¹ • (volume : Measure ℝ).restrict I := by
  let c := ENNReal.ofReal T
  let e := AddCircle.measurableEquivIoc T (-Real.pi)
  have hc : c≠0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hVol : (volume : Measure A).map crossoverRankOnePrincipalAngle=(volume : Measure ℝ).restrict I := by
    change (volume : Measure A).map (Subtype.val ∘ e) = _
    rw [← Measure.map_map measurable_subtype_coe e.measurable]
    have he := (@AddCircle.measurePreserving_equivIoc T _ (-Real.pi)).map_eq
    rw [show ((volume : Measure A).map e) = Measure.comap Subtype.val volume from he,
      map_comap_subtype_coe measurableSet_Ioc,show -Real.pi+T=Real.pi by ring]
  rw [AddCircle.volume_eq_smul_haarAddCircle,
    Measure.map_smul _ measurable_crossoverRankOnePrincipalAngle.aemeasurable] at hVol
  rw [← hVol,smul_smul,ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top,one_smul]

theorem map_crossoverRankOneFreePrincipalAngles :
    (Measure.pi (fun _ : Fin l ↦ (AddCircle.haarAddCircle : Measure A))).map
        (fun u : Fin l → A ↦ fun i ↦ crossoverRankOnePrincipalAngle (u i)) =
      ((ENNReal.ofReal T)⁻¹)^l • (volume : Measure V).restrict (univ.pi fun _ ↦ I) := by
  let c := (ENNReal.ofReal T)⁻¹
  let ν := (volume : Measure ℝ).restrict I
  have h := Measure.pi_map_pi (μ:=fun _ : Fin l ↦ (AddCircle.haarAddCircle : Measure A))
    (f:=fun _ ↦ crossoverRankOnePrincipalAngle)
    (fun _ ↦ measurable_crossoverRankOnePrincipalAngle.aemeasurable)
  rw [h]
  simp only [map_crossoverRankOnePrincipalAngle_haar]
  change Measure.pi (fun _ : Fin l ↦ c • ν)=_
  rw [volume_pi,Measure.restrict_pi_pi]
  let μ : Fin l → Measure ℝ := fun _ ↦ c • ν
  have hSigma : ∀ i, SigmaFinite (μ i) := fun _ ↦ by
    change SigmaFinite (c • ν)
    have hEq : c • ν = (AddCircle.haarAddCircle : Measure A).map crossoverRankOnePrincipalAngle :=
      map_crossoverRankOnePrincipalAngle_haar.symm
    rw [hEq]
    have : IsProbabilityMeasure ((AddCircle.haarAddCircle : Measure A).map crossoverRankOnePrincipalAngle) :=
      (Measure.isProbabilityMeasure_map_iff measurable_crossoverRankOnePrincipalAngle.aemeasurable).mpr inferInstance
    infer_instance
  change Measure.pi μ=c^l • Measure.pi (fun _ : Fin l ↦ ν)
  refine @Measure.pi_eq (Fin l) (fun _ ↦ ℝ) _ _ μ hSigma _ (fun b _ ↦ ?_)
  rw [Measure.smul_apply,Measure.pi_pi]
  simp only [μ,Measure.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]

def crossoverRankOneClosedPrincipalAngles (v : Fin l → A) : J → ℝ :=
  crossoverRankOnePrincipalAngle ∘ crossoverRankOneFreeCircleArray v

def crossoverRankOneRealWindingArray (m : ℤ) (z : V) : J → ℝ :=
  Fin.snoc z (T*(m:ℝ)-∑ i,z i)

theorem continuous_crossoverRankOneRealWindingArray (m : ℤ) :
    Continuous (crossoverRankOneRealWindingArray (l:=l) m) := by
  refine continuous_pi fun i ↦ ?_
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [crossoverRankOneRealWindingArray,Fin.snoc_last]
    exact continuous_const.sub (continuous_finsetSum _ fun j _ ↦ continuous_apply j)
  · simp only [crossoverRankOneRealWindingArray,Fin.snoc_castSucc]
    exact continuous_apply j

theorem sum_crossoverRankOneRealWindingArray (m : ℤ) (z : V) :
    (∑ i, crossoverRankOneRealWindingArray m z i)=T*(m:ℝ) := by
  simp only [crossoverRankOneRealWindingArray,Fin.sum_univ_castSucc,Fin.snoc_last,Fin.snoc_castSucc]
  ring

theorem exists_crossoverRankOneRealWindingArray_eq_closed (v : Fin l → A) :
    ∃ m ∈ crossoverRankOneAdmissibleWindings (l+1),
      crossoverRankOneRealWindingArray m (crossoverRankOnePrincipalAngle ∘ v)=
        crossoverRankOneClosedPrincipalAngles v := by
  let y := crossoverRankOneClosedPrincipalAngles v
  have hCircle : (((∑ i, y i):ℝ):A)=0 := by
    change (QuotientAddGroup.mk' (AddSubgroup.zmultiples T)) (∑ i, y i)=0
    rw [_root_.map_sum]
    change (∑ i, (y i:A))=0
    simp only [y,crossoverRankOneClosedPrincipalAngles,Function.comp_apply,coe_crossoverRankOnePrincipalAngle]
    exact sum_crossoverRankOneFreeCircleArray v
  obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff T).mp hCircle
  have hSum : (∑ i, y i)=T*(m:ℝ) := by simpa only [zsmul_eq_mul,mul_comm] using hm.symm
  have hy (i : J) : |y i|≤Real.pi := abs_le.mpr ⟨(crossoverRankOnePrincipalAngle_mem _).1.le,
    (crossoverRankOnePrincipalAngle_mem _).2⟩
  refine ⟨m,mem_crossoverRankOneAdmissibleWindings y m hSum hy,?_⟩
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.sum_univ_castSucc] at hSum
    simp only [y,crossoverRankOneClosedPrincipalAngles,crossoverRankOneFreeCircleArray,Function.comp_apply,
      Fin.snoc_castSucc,Fin.snoc_last] at hSum
    simp only [crossoverRankOneRealWindingArray,Fin.snoc_last,Function.comp_apply,
      crossoverRankOneClosedPrincipalAngles,crossoverRankOneFreeCircleArray,Fin.snoc_last]
    linarith only [hSum]
  · simp only [crossoverRankOneRealWindingArray,crossoverRankOneClosedPrincipalAngles,
      crossoverRankOneFreeCircleArray,Function.comp_apply,Fin.snoc_castSucc]

theorem crossoverRankOneRealWindingArray_eq_of_principal (v : Fin l → A) (m : ℤ)
    (h : ∀ i, crossoverRankOneRealWindingArray m (crossoverRankOnePrincipalAngle ∘ v) i∈I) :
    crossoverRankOneRealWindingArray m (crossoverRankOnePrincipalAngle ∘ v)=
      crossoverRankOneClosedPrincipalAngles v := by
  let y := crossoverRankOneRealWindingArray m (crossoverRankOnePrincipalAngle ∘ v)
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have hCircle : (y (Fin.last l):A)=crossoverRankOneFreeCircleArray v (Fin.last l) := by
      unfold y crossoverRankOneRealWindingArray crossoverRankOneFreeCircleArray
      rw [Fin.snoc_last,Fin.snoc_last,AddCircle.coe_sub,show ((T*(m:ℝ)):A)=0 by
        rw [AddCircle.coe_eq_zero_iff T]
        exact ⟨m,by simp [zsmul_eq_mul,mul_comm]⟩]
      rw [zero_sub]
      congr 1
      change (QuotientAddGroup.mk' (AddSubgroup.zmultiples T)) (∑ i, crossoverRankOnePrincipalAngle (v i))=_
      rw [_root_.map_sum]
      exact Finset.sum_congr rfl (fun i _ ↦ coe_crossoverRankOnePrincipalAngle (v i))
    rw [← crossoverRankOnePrincipalAngle_coe (h (Fin.last l)),hCircle]
    rfl
  · simp only [crossoverRankOneRealWindingArray,crossoverRankOneClosedPrincipalAngles,
      crossoverRankOneFreeCircleArray,Function.comp_apply,Fin.snoc_castSucc]

end NHBandPoisson
