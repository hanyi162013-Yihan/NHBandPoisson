module

public import NHBandPoisson.CrossoverContinuumPalmDisplacement

/-! The displacement law is independent of the sampled spatial
location and has a uniform exponential tail. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "A" => AddCircle (1:ℝ)
local notation "H" => (AddCircle.haarAddCircle : Measure A)
local notation "Z" => P × (A × A)
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

def crossoverPalmDisplacementEvent (b : ℝ) : Set A :=
  {y | (crossoverRankOneMarkTimeIco y:ℝ)∈Icc b (1-b)}

theorem measurableSet_crossoverPalmDisplacementEvent (b : ℝ) :
    MeasurableSet (crossoverPalmDisplacementEvent b) :=
  (measurable_subtype_coe.comp measurable_crossoverRankOneMarkTimeIco) measurableSet_Icc

theorem crossoverContinuumPalmSamplingLaw_location_displacement_apply
    (T : ℝ≥0) (s e : Set A) (hs : MeasurableSet s) (he : MeasurableSet e) :
    crossoverContinuumPalmSamplingLaw T
      {z : Z×A | z.2∈s ∧ z.2-z.1.2.1∈e} =
      (H) s * crossoverContinuumPalmDisplacementLaw T e := by
  let : SFinite (crossoverContinuumPalmDisplacementLaw T) := by
    unfold crossoverContinuumPalmDisplacementLaw crossoverRankOneRelativeMarkLaw
    infer_instance
  let L (z : Z×A) := (z.2,z.2-z.1.2.1)
  have hL : Measurable L := measurable_snd.prodMk (measurable_snd.sub measurable_fst.snd.fst)
  change crossoverContinuumPalmSamplingLaw T (L ⁻¹' (s ×ˢ e)) = _
  rw [← Measure.map_apply hL (hs.prod he),map_crossoverContinuumPalmSamplingLaw_location_displacement,
    Measure.prod_prod]

theorem crossoverContinuumPalmDisplacementLaw_tail_eq {T : ℝ≥0} (hT : 0<T) (b : ℝ) :
    crossoverContinuumPalmDisplacementLaw T (crossoverPalmDisplacementEvent b) =
      ENNReal.ofReal (∫ z : Z,crossoverCirclePalmTail T b z.1 z.2.1 z.2.2
        ∂((crossoverBrownianBridgePathLaw T:Measure P).prod (crossoverRankOneMarkLaw T))) := by
  classical
  let μ := (crossoverBrownianBridgePathLaw T:Measure P).prod (crossoverRankOneMarkLaw T)
  let E := crossoverPalmDisplacementEvent b
  let B : Set (Z×A) := {z | z.2-z.1.2.1∈E}
  let J (z : Z×A) := crossoverCirclePalmNormalizedDensity T z.1.1 z.1.2.1 z.1.2.2 z.2
  let F (z : Z) := crossoverCirclePalmTail T b z.1 z.2.1 z.2.2
  let : SFinite (crossoverRankOneMarkLaw T) := by unfold crossoverRankOneMarkLaw; infer_instance
  let : IsProbabilityMeasure (crossoverRankOneMarkLaw T) := isProbabilityMeasure_crossoverRankOneMarkLaw hT
  have hJ : Measurable J := measurable_crossoverCirclePalmNormalizedDensity T
  have hE : MeasurableSet E := measurableSet_crossoverPalmDisplacementEvent b
  have hB : MeasurableSet B := (measurable_snd.sub measurable_fst.snd.fst) hE
  have hF : Integrable F μ := (integrable_const (μ:=μ) (1:ℝ)).mono'
    (measurable_crossoverCirclePalmTail T b).aestronglyMeasurable (ae_of_all _ fun z ↦ by
      have hh := crossoverCirclePalmTail_nonneg_le_one T b z.1 z.2.1 z.2.2
      change ‖crossoverCirclePalmTail T b z.1 z.2.1 z.2.2‖≤1
      rw [Real.norm_of_nonneg hh.1]
      exact hh.2)
  have h := crossoverContinuumPalmSamplingLaw_location_displacement_apply T univ E MeasurableSet.univ hE
  simp only [mem_univ,true_and,measure_univ,one_mul] at h
  rw [← h]
  change ((μ.prod H).withDensity (fun z ↦ ENNReal.ofReal (J z))) B=_
  rw [withDensity_apply _ hB,← lintegral_indicator hB,
    lintegral_prod (B.indicator (fun z ↦ ENNReal.ofReal (J z)))
      ((hJ.ennreal_ofReal.indicator hB).aemeasurable),
    ofReal_integral_eq_lintegral_ofReal hF (ae_of_all _ fun z ↦
      (crossoverCirclePalmTail_nonneg_le_one T b z.1 z.2.1 z.2.2).1)]
  refine lintegral_congr fun z ↦ ?_
  let D : Set A := {x | x-z.2.1∈E}
  have hD : MeasurableSet D := (measurable_id.sub_const _ ) hE
  have hM : (∫⁻ x : A,B.indicator (fun z ↦ ENNReal.ofReal (J z)) (z,x) ∂H)=
      ∫⁻ x : A,ENNReal.ofReal (D.indicator (crossoverCirclePalmNormalizedDensity T z.1 z.2.1 z.2.2) x) ∂H := by
    apply lintegral_congr
    intro x
    by_cases hx : x∈D
    · have hz : (z,x)∈B := hx
      simp only [indicator_of_mem hx,indicator_of_mem hz,J]
    · have hz : (z,x)∉B := hx
      simp only [indicator_of_notMem hx,indicator_of_notMem hz,ENNReal.ofReal_zero]
  rw [hM,← ofReal_integral_eq_lintegral_ofReal
    ((integrable_crossoverCirclePalmNormalizedDensity T z.1 z.2.1 z.2.2).indicator hD)
    (ae_of_all _ fun x ↦ indicator_nonneg (fun _ _ ↦
      (crossoverCirclePalmNormalizedDensity_pos T z.1 z.2.1 z.2.2 x).le) x)]
  congr 1
  unfold F
  rw [crossoverCirclePalmTail_eq_profileMass]
  apply integral_congr_ae
  refine ae_of_all _ fun x ↦ ?_
  change D.indicator (crossoverCirclePalmNormalizedDensity T z.1 z.2.1 z.2.2) x =
    (if (crossoverRankOneMarkTimeIco (x-z.2.1):ℝ)∈Icc b (1-b) then
      crossoverRankOnePalmProfile T (z.1,(z.2.1,z.2.2)) (crossoverRankOneMarkTimeIco x) else 0)
  have he : x∈D ↔ (crossoverRankOneMarkTimeIco (x-z.2.1):ℝ)∈Icc b (1-b) := Iff.rfl
  by_cases hx : x∈D
  · rw [indicator_of_mem hx,ite_eq_left (he.mp hx),crossoverCirclePalmNormalizedDensity_eq_profile]
  · rw [indicator_of_notMem hx,ite_eq_right (fun h ↦ hx (he.mpr h))]

theorem exists_crossoverContinuumPalmSamplingLaw_conditional_tail_le :
    ∃ c C : ℝ, 0<c ∧ 0≤C ∧ ∀ {T : ℝ≥0}, 2≤(T:ℝ) → ∀ {b : ℝ}, 0≤b → b≤1/2 →
      ∀ {s : Set A}, MeasurableSet s →
        crossoverContinuumPalmSamplingLaw T
          {z : Z×A | z.2∈s ∧ z.2-z.1.2.1∈crossoverPalmDisplacementEvent b} ≤
          (H) s*ENNReal.ofReal (C*Real.exp (-c*(T:ℝ)*b)) := by
  obtain ⟨c,C,hc,hC,hSep⟩ := exists_integral_crossoverCirclePalmTail_le
  refine ⟨c,C,hc,hC,?_⟩
  intro T hT b hb hb₁ s hs
  rw [crossoverContinuumPalmSamplingLaw_location_displacement_apply T s _
    hs (measurableSet_crossoverPalmDisplacementEvent b),
    crossoverContinuumPalmDisplacementLaw_tail_eq (by exact_mod_cast (show (0:ℝ)<T by linarith))]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hSep hT hb hb₁))

end NHBandPoisson
