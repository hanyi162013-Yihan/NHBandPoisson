module

public import NHBandPoisson.CrossoverPalmCircleCoordinates
public import NHBandPoisson.CrossoverArcCircleHeatTail

/-! The second winding mark lies in the middle half of the circle
relative to the first mark, up to an exponentially small probability. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace NHBandPoisson

local notation "A" => AddCircle (1:ℝ)
local notation "H" => (AddCircle.haarAddCircle : Measure A)
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

def crossoverPalmMarkBad : Set (A×A) :=
  {p | (crossoverRankOneMarkTimeIco (p.2-p.1):ℝ)∉Icc (1/4) (3/4)}

theorem measurableSet_crossoverPalmMarkBad : MeasurableSet crossoverPalmMarkBad :=
  (measurable_subtype_coe.comp (measurable_crossoverRankOneMarkTimeIco.comp
    (measurable_snd.sub measurable_fst))) measurableSet_Icc.compl

theorem crossoverRankOneMarkDensity_toReal_le_of_bad {T : ℝ≥0} (hT : 2≤(T:ℝ))
    {p : A×A} (hp : p∈crossoverPalmMarkBad) :
    (crossoverRankOneMarkDensity T p.1 p.2).toReal ≤
      2176*Real.exp (-(T:ℝ)/128) := by
  let t := (crossoverRankOneMarkTimeIco (p.2-p.1):ℝ)
  let x := t-1/2
  have hx : |x|≤1/2 := by
    apply abs_le.mpr
    have h₀ : 0≤t := (crossoverRankOneMarkTimeIco (p.2-p.1)).property.1
    have h₁ : t≤1 := (crossoverRankOneMarkTimeIco (p.2-p.1)).property.2
    dsimp [x]
    constructor <;> linarith
  have hx' : 1/4≤|x| := by
    change t∉Icc (1/4) (3/4) at hp
    by_contra! h
    apply hp
    have h₂ := abs_lt.mp h
    dsimp [x] at h₂
    exact ⟨by linarith only [h₂.1],by linarith only [h₂.2]⟩
  have hEq : ((x:ℝ):A)=p.2-p.1+(((1/2:ℝ)):A) := by
    have h := crossoverRankOneMarkTimeIco_coe_circle (p.2-p.1)
    change ((t:ℝ):A)=_ at h
    unfold x
    rw [AddCircle.coe_sub,h]
    have hHalf : (-((1/2:ℝ):A))=((1/2:ℝ):A) := by
      apply neg_eq_iff_add_eq_zero.mpr
      rw [← AddCircle.coe_add,show (1/2:ℝ)+1/2=1 by norm_num,AddCircle.coe_period]
    rw [sub_eq_add_neg,hHalf]
  have h := crossoverArcCircleHeatValue_inv_far_le hT hx hx'
  rw [show Real.toNNReal ((T:ℝ)⁻¹)=T⁻¹ by
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr T.coe_nonneg),NNReal.coe_inv]] at h
  unfold crossoverArcCircleHeatValue at h
  rw [hEq] at h
  refine h.trans ?_
  have hSqrt : Real.sqrt (T:ℝ)≤128*Real.exp ((T:ℝ)/128) := by
    have h₁ := Real.sqrt_le_self_iff.mpr (Or.inr (show (1:ℝ)≤T by linarith))
    have h₂ := Real.add_one_le_exp ((T:ℝ)/128)
    linarith
  calc
    _ ≤ 17*(128*Real.exp ((T:ℝ)/128))*Real.exp (-(T:ℝ)/64) := by gcongr
    _ = 2176*Real.exp (-(T:ℝ)/128) := by
      rw [show (17:ℝ)*(128*Real.exp ((T:ℝ)/128))=2176*Real.exp ((T:ℝ)/128) by ring,
        mul_assoc,← Real.exp_add]
      congr 1
      ring

theorem measureReal_crossoverPalmMarkBad_le {T : ℝ≥0} (hT : 2≤(T:ℝ)) :
    (crossoverRankOneMarkLaw T).real crossoverPalmMarkBad ≤
      2176*Real.exp (-(T:ℝ)/128) := by
  let μ := (H).prod H
  let E := crossoverPalmMarkBad
  let B : ℝ := 2176*Real.exp (-(T:ℝ)/128)
  have hB : 0≤B := by dsimp [B]; positivity
  have hT₀ : 0<T := by exact_mod_cast (show (0:ℝ)<T by linarith)
  have hM : crossoverRankOneMarkLaw T E ≤ ENNReal.ofReal B := by
    unfold crossoverRankOneMarkLaw
    rw [withDensity_apply _ measurableSet_crossoverPalmMarkBad]
    have hD (p : A×A) (hp : p∈E) : crossoverRankOneMarkDensity T p.1 p.2≤ENNReal.ofReal B := by
      have hTop : crossoverRankOneMarkDensity T p.1 p.2≠⊤ :=
        ginibreCircleHeatKernel_ne_top _ (inv_pos.mpr hT₀) _
      rw [← ENNReal.ofReal_toReal hTop]
      exact ENNReal.ofReal_le_ofReal (crossoverRankOneMarkDensity_toReal_le_of_bad hT hp)
    have hL := lintegral_mono_ae ((ae_restrict_mem (μ:=μ) measurableSet_crossoverPalmMarkBad).mono hD)
    refine hL.trans ?_
    rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact mul_le_of_le_one_right' ((measure_mono (subset_univ E)).trans_eq measure_univ)
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hM
  rwa [ENNReal.toReal_ofReal hB] at h

end NHBandPoisson
