module

public import NHBandPoisson.CrossoverCirclePalmNormalized
public import NHBandPoisson.CrossoverPalmRelativeMarkLaw

/-! The omitted-block mark and the sampled location's displacement
factor as a uniform anchor and a displacement law. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "A" => AddCircle (1:ℝ)
local notation "H" => (AddCircle.haarAddCircle : Measure A)
local notation "Z" => P × (A × A)
local notation "B" => (P × A) × A
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

def crossoverContinuumPalmSamplingLaw (T : ℝ≥0) : Measure (Z×A) :=
  (((crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverRankOneMarkLaw T)).prod H).withDensity
    (fun z ↦ ENNReal.ofReal (crossoverCirclePalmNormalizedDensity T z.1.1 z.1.2.1 z.1.2.2 z.2))

def crossoverContinuumPalmDisplacementLaw (T : ℝ≥0) : Measure A :=
  ((((crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverRankOneRelativeMarkLaw T)).prod H).withDensity
    (fun z : B ↦ ENNReal.ofReal (crossoverAnchoredPalmNormalizedDensity T z.1.1 z.1.2 z.2))).map Prod.snd

theorem isProbabilityMeasure_crossoverContinuumPalmSamplingLaw {T : ℝ≥0} (hT : 0<T) :
    IsProbabilityMeasure (crossoverContinuumPalmSamplingLaw T) := by
  let ν := crossoverRankOneMarkLaw T
  let : IsProbabilityMeasure ν := isProbabilityMeasure_crossoverRankOneMarkLaw hT
  let μ := (crossoverBrownianBridgePathLaw T : Measure P).prod ν
  let F (z : Z×A) := ENNReal.ofReal (crossoverCirclePalmNormalizedDensity T z.1.1 z.1.2.1 z.1.2.2 z.2)
  have hF : Measurable F := (measurable_crossoverCirclePalmNormalizedDensity T).ennreal_ofReal
  constructor
  change ((μ.prod H).withDensity F) univ=1
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,lintegral_prod F hF.aemeasurable]
  have h (z : Z) : (∫⁻ x : A,F (z,x) ∂H)=1 := by
    unfold F
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_crossoverCirclePalmNormalizedDensity T z.1 z.2.1 z.2.2)
      (ae_of_all _ fun x ↦ (crossoverCirclePalmNormalizedDensity_pos T z.1 z.2.1 z.2.2 x).le),
      integral_crossoverCirclePalmNormalizedDensity,ENNReal.ofReal_one]
  simp_rw [h,lintegral_const,measure_univ,mul_one]

private theorem lintegral_crossoverContinuumPalmSamplingLaw_anchor_displacement
    (T : ℝ≥0) (g : A×A→ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z : Z×A,g (z.1.2.1,z.2-z.1.2.1) ∂crossoverContinuumPalmSamplingLaw T) =
      ∫⁻ p : A×A,∫⁻ f : P,∫⁻ y : A,
        ENNReal.ofReal (crossoverAnchoredPalmNormalizedDensity T f (p.2-p.1) y)*g (p.1,y)
        ∂H ∂(crossoverBrownianBridgePathLaw T:Measure P) ∂crossoverRankOneMarkLaw T := by
  let μ := (crossoverBrownianBridgePathLaw T:Measure P)
  let ν := crossoverRankOneMarkLaw T
  let F (z : Z×A) := ENNReal.ofReal (crossoverCirclePalmNormalizedDensity T z.1.1 z.1.2.1 z.1.2.2 z.2)
  let G (z : Z×A) := g (z.1.2.1,z.2-z.1.2.1)
  have hF : Measurable F := (measurable_crossoverCirclePalmNormalizedDensity T).ennreal_ofReal
  have hG : Measurable G := hg.comp (measurable_fst.snd.fst.prodMk
    (measurable_snd.sub measurable_fst.snd.fst))
  let : SFinite ν := by unfold ν crossoverRankOneMarkLaw; infer_instance
  change (∫⁻ z : Z×A,G z ∂((μ.prod ν).prod H).withDensity F)=_
  rw [lintegral_withDensity_eq_lintegral_mul _ hF hG]
  let K (z : Z) := ∫⁻ x : A,F (z,x)*G (z,x) ∂H
  have hK : Measurable K := (hF.mul hG).lintegral_prod_right'
  have hProd : (∫⁻ z,F z*G z ∂(μ.prod ν).prod H)=∫⁻ z,K z ∂μ.prod ν :=
    lintegral_prod (fun z : Z×A ↦ F z*G z) (hF.mul hG).aemeasurable
  change (∫⁻ z,F z*G z ∂(μ.prod ν).prod H)=_
  rw [hProd,lintegral_prod_symm K hK.aemeasurable]
  refine lintegral_congr fun p ↦ ?_
  let r := crossoverRankOneMarkTimeIco p.1
  let L := crossoverReanchorBridge r
  let J (f : P) := ∫⁻ y : A,ENNReal.ofReal (crossoverAnchoredPalmNormalizedDensity T f (p.2-p.1) y)*
    g (p.1,y) ∂H
  have hJMeas : Measurable J := by
    have hC : Measurable (fun z : P×A ↦ ((z.1,p.2-p.1),z.2)) :=
      (measurable_fst.prodMk measurable_const).prodMk measurable_snd
    have hD := ((measurable_crossoverAnchoredPalmNormalizedDensity T).comp hC).ennreal_ofReal
    have hTest : Measurable (fun z : P×A ↦ g (p.1,z.2)) :=
      hg.comp (measurable_const.prodMk measurable_snd)
    exact (hD.mul hTest).lintegral_prod_right'
  have hEq : (fun f : P ↦ K (f,p))=ᵐ[μ] fun f ↦ J (L f) := by
    filter_upwards [ae_crossoverBrownianBridgePathLaw_periodic (T:ℝ)] with f hf
    unfold K
    rw [← lintegral_add_left_eq_self (μ:=H) (fun x : A ↦ F ((f,p),x)*G ((f,p),x)) p.1]
    refine lintegral_congr fun y ↦ ?_
    change ENNReal.ofReal (crossoverCirclePalmNormalizedDensity T f p.1 p.2 (p.1+y))*
      g (p.1,p.1+y-p.1) = _
    rw [show p.1+y-p.1=y by abel,crossoverCirclePalmNormalizedDensity_translate T f hf]
  have hMap := congrArg ProbabilityMeasure.toMeasure (map_crossoverBrownianBridgePathLaw_reanchor
    T.coe_nonneg r (crossoverRankOneMarkTimeIco_lt_one p.1))
  rw [ProbabilityMeasure.toMeasure_map] at hMap
  rw [lintegral_congr_ae hEq,← lintegral_map hJMeas L.continuous.measurable,hMap]

set_option maxHeartbeats 1700000 in
theorem map_crossoverContinuumPalmSamplingLaw_anchor_displacement (T : ℝ≥0) :
    (crossoverContinuumPalmSamplingLaw T).map (fun z : Z×A ↦ (z.1.2.1,z.2-z.1.2.1)) =
      (H).prod (crossoverContinuumPalmDisplacementLaw T) := by
  let μ := (crossoverBrownianBridgePathLaw T : Measure P)
  let ν := crossoverRankOneRelativeMarkLaw T
  let η := crossoverContinuumPalmDisplacementLaw T
  let : SFinite ν := by unfold ν crossoverRankOneRelativeMarkLaw; infer_instance
  let : SFinite η := by unfold η crossoverContinuumPalmDisplacementLaw; infer_instance
  let W (z : B) := ENNReal.ofReal (crossoverAnchoredPalmNormalizedDensity T z.1.1 z.1.2 z.2)
  have hW : Measurable W := (measurable_crossoverAnchoredPalmNormalizedDensity T).ennreal_ofReal
  let L (z : Z×A) := (z.1.2.1,z.2-z.1.2.1)
  have hL : Measurable L := measurable_fst.snd.fst.prodMk
    (measurable_snd.sub measurable_fst.snd.fst)
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg hL]
  change (∫⁻ z : Z×A,g (z.1.2.1,z.2-z.1.2.1) ∂crossoverContinuumPalmSamplingLaw T)=_
  rw [lintegral_crossoverContinuumPalmSamplingLaw_anchor_displacement T g hg]
  let J (p : A×A) := ∫⁻ f : P,∫⁻ y : A,W ((f,p.2),y)*g (p.1,y) ∂H ∂μ
  have hJ : Measurable J := by
    have ha : Measurable (fun z : ((A×A)×P)×A ↦ ((z.1.2,z.1.1.2),z.2)) :=
      (measurable_fst.snd.prodMk measurable_fst.fst.snd).prodMk measurable_snd
    have hb : Measurable (fun z : ((A×A)×P)×A ↦ (z.1.1.1,z.2)) :=
      measurable_fst.fst.fst.prodMk measurable_snd
    exact ((hW.comp ha).mul (hg.comp hb)).lintegral_prod_right'.lintegral_prod_right'
  change (∫⁻ p : A×A,J (p.1,p.2-p.1) ∂crossoverRankOneMarkLaw T)=∫⁻ p,g p ∂(H).prod η
  have hR : Measurable (fun p : A×A ↦ (p.1,p.2-p.1)) :=
    measurable_fst.prodMk (measurable_snd.sub measurable_fst)
  rw [← lintegral_map hJ hR,map_crossoverRankOneMarkLaw_relative,
    lintegral_prod J hJ.aemeasurable,lintegral_prod g hg.aemeasurable]
  refine lintegral_congr fun p ↦ ?_
  let V (z : B) := g (p,z.2)
  have hV : Measurable V := hg.comp ((measurable_const (a:=p)).prodMk measurable_snd)
  have hEval : Measurable (fun y : A ↦ g (p,y)) :=
    hg.comp ((measurable_const (a:=p)).prodMk measurable_id)
  change (∫⁻ s : A,J (p,s) ∂ν)=∫⁻ y,g (p,y) ∂η
  change _=(∫⁻ y,g (p,y) ∂(((μ.prod ν).prod H).withDensity W).map Prod.snd)
  rw [lintegral_map hEval measurable_snd]
  change _=(∫⁻ z : B,V z ∂((μ.prod ν).prod H).withDensity W)
  rw [lintegral_withDensity_eq_lintegral_mul _ hW hV,lintegral_prod _ (hW.mul hV).aemeasurable]
  let K (z : P×A) := ∫⁻ y : A,W (z,y)*V (z,y) ∂H
  have hK : Measurable K := (hW.mul hV).lintegral_prod_right'
  change _=∫⁻ z,K z ∂μ.prod ν
  rw [lintegral_prod_symm K hK.aemeasurable]

theorem map_crossoverContinuumPalmSamplingLaw_location_displacement (T : ℝ≥0) :
    (crossoverContinuumPalmSamplingLaw T).map (fun z : Z×A ↦ (z.2,z.2-z.1.2.1)) =
      (H).prod (crossoverContinuumPalmDisplacementLaw T) := by
  let L (z : Z×A) := (z.1.2.1,z.2-z.1.2.1)
  let Q (p : A×A) := (p.1+p.2,p.2)
  have hL : Measurable L := measurable_fst.snd.fst.prodMk
    (measurable_snd.sub measurable_fst.snd.fst)
  have hQ : Measurable Q := (measurable_fst.add measurable_snd).prodMk measurable_snd
  have he : Q ∘ L=(fun z : Z×A ↦ (z.2,z.2-z.1.2.1)) := by
    funext z
    change (z.1.2.1+(z.2-z.1.2.1),z.2-z.1.2.1)=(z.2,z.2-z.1.2.1)
    rw [show z.1.2.1+(z.2-z.1.2.1)=z.2 by abel]
  rw [← he,← Measure.map_map hQ hL]
  change ((crossoverContinuumPalmSamplingLaw T).map
    (fun z : Z×A ↦ (z.1.2.1,z.2-z.1.2.1))).map Q=_
  rw [map_crossoverContinuumPalmSamplingLaw_anchor_displacement]
  let : SFinite (crossoverContinuumPalmDisplacementLaw T) := by
    unfold crossoverContinuumPalmDisplacementLaw crossoverRankOneRelativeMarkLaw
    infer_instance
  exact map_crossoverHaar_product_add_right _

end NHBandPoisson
