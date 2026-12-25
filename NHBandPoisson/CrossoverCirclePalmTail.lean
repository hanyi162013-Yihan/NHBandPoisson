module

public import NHBandPoisson.CrossoverPalmCircleCoordinates

/-! Reanchoring at the omitted-block mark transports the normalized
circle tail to the anchored Brownian bridge tail. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "A" => AddCircle (1:ℝ)
local notation "H" => (AddCircle.haarAddCircle : Measure A)
local notation "π₀" => projIcc (0:ℝ) 1 zero_le_one
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

def crossoverCirclePalmDensity (T : ℝ) (f : P) (p q x : A) : ℝ :=
  Real.exp (f (crossoverRankOneMarkTimeIco x) +
    crossoverBridgeDrift T (crossoverRankOneMarkTimeIco p)
      (crossoverRankOneMarkTimeIco q) (crossoverRankOneMarkTimeIco x))

def crossoverCirclePalmTail (T b : ℝ) (f : P) (p q : A) : ℝ :=
  (∫ x : A, (if (crossoverRankOneMarkTimeIco (x-p):ℝ)∈Icc b (1-b) then
    crossoverCirclePalmDensity T f p q x else 0) ∂H) /
  (∫ x : A, crossoverCirclePalmDensity T f p q x ∂H)

private theorem integral_crossover_translate_haarAddCircle_to_Ico (p : A) (F : A→ℝ) :
    (∫ x : A,F x ∂H) = ∫ x in Ico (0:ℝ) 1,F (p+(x:A)) := by
  rw [← integral_add_left_eq_self (μ:=H) (f:=F) p,AddCircle.integral_haarAddCircle,inv_one,one_smul,
    ← AddCircle.integral_preimage (1:ℝ) 0]
  rw [zero_add,integral_Ico_eq_integral_Ioc]

theorem crossoverCirclePalmDensity_translate (T : ℝ) (f : P) (hf : f 1=f 0)
    (p q y : A) :
    let r := crossoverRankOneMarkTimeIco p
    let v := crossoverRankOneMarkTimeIco q
    crossoverCirclePalmDensity T f p q (p+y) =
      Real.exp (f r+crossoverBridgeDrift T r v r) *
        crossoverAnchoredPalmDensity T (crossoverRankOneMarkTimeIco (q-p))
          (crossoverReanchorBridge r f) (crossoverRankOneMarkTimeIco y) := by
  intro r v
  let u := crossoverRankOneMarkTimeIco y
  have hr := crossoverRankOneMarkTimeIco_lt_one p
  let w := crossoverBridgeWrappedTime r hr u
  have hA := crossoverBridgeWrappedTime_add p u
  have hy := crossoverRankOneMarkTimeIco_coe_circle y
  rw [hy] at hA
  have hRe := crossoverReanchorBridge_apply r hr f hf u
  have hWrap : (w:ℝ)=crossoverBrownianCyclicWrap r u := rfl
  have hDrift := crossoverBridgeDrift_sub_peak T r v w
  rw [hWrap,crossoverCircularForward_wrap r u (crossoverRankOneMarkTimeIco_lt_one y),
    crossoverCircularForward_marks p q] at hDrift
  have hP : π₀ (u:ℝ)=u := projIcc_of_mem _ u.property
  unfold crossoverCirclePalmDensity crossoverAnchoredPalmDensity
  change Real.exp (f (crossoverRankOneMarkTimeIco (p+y))+
    crossoverBridgeDrift T r v (crossoverRankOneMarkTimeIco (p+y))) =
    Real.exp (f r+crossoverBridgeDrift T r v r) *
      Real.exp (crossoverReanchorBridge r f (π₀ (u:ℝ))-
        T*unitIntervalBridgeCovarianceKernel u (crossoverRankOneMarkTimeIco (q-p)))
  rw [← hA,hP,hRe,← Real.exp_add]
  apply congrArg Real.exp
  linarith

theorem crossoverCirclePalmTail_eq_anchored (T b : ℝ) (hb : 0≤b)
    (f : P) (hf : f 1=f 0) (p q : A) :
    crossoverCirclePalmTail T b f p q =
      crossoverAnchoredPalmTail T (crossoverRankOneMarkTimeIco (q-p)) b
        (crossoverReanchorBridge (crossoverRankOneMarkTimeIco p) f) := by
  let r := crossoverRankOneMarkTimeIco p
  let v := crossoverRankOneMarkTimeIco q
  let s := (crossoverRankOneMarkTimeIco (q-p):ℝ)
  let g := crossoverReanchorBridge r f
  let G := crossoverAnchoredPalmDensity T s g
  let D := crossoverCirclePalmDensity T f p q
  let M := Real.exp (f r+crossoverBridgeDrift T r v r)
  have hEval (x : ℝ) (hx : x∈Ico 0 1) : D (p+(x:A)) = M*G x := by
    have h := crossoverCirclePalmDensity_translate T f hf p q (x:A)
    rw [crossoverRankOneMarkTimeIco_coe_of_mem_Ico hx] at h
    exact h
  have hDen : (∫ z : A,D z ∂H) = M*(∫ x in Icc (0:ℝ) 1,G x) := by
    rw [integral_crossover_translate_haarAddCircle_to_Ico p,integral_Icc_eq_integral_Ico,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ico hEval
  let E := Icc b (1-b)
  have hSub : E ⊆ Icc 0 1 := Icc_subset_Icc hb (by linarith)
  have hNum : (∫ z : A,(if (crossoverRankOneMarkTimeIco (z-p):ℝ)∈E then D z else 0) ∂H) =
      M*(∫ x in E,G x) := by
    rw [integral_crossover_translate_haarAddCircle_to_Ico p,← integral_const_mul]
    have he (x : ℝ) (hx : x∈Ico 0 1) :
        (if (crossoverRankOneMarkTimeIco (p+(x:A)-p):ℝ)∈E then D (p+(x:A)) else 0) =
          E.indicator (fun u ↦ M*G u) x := by
      rw [show p+(x:A)-p=(x:A) by abel,crossoverRankOneMarkTimeIco_coe_of_mem_Ico hx,
        hEval x hx,Set.indicator]
      by_cases hxE : x∈E <;> simp only [hxE,ite_true,ite_false]
    rw [setIntegral_congr_fun measurableSet_Ico he,← integral_Icc_eq_integral_Ico,
      integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc]
    rw [show E∩Icc (0:ℝ) 1=E from inter_eq_left.mpr hSub]
  change (∫ z : A,(if (crossoverRankOneMarkTimeIco (z-p):ℝ)∈E then D z else 0) ∂H) /
    (∫ z : A,D z ∂H) = (∫ x in E,G x)/(∫ x in Icc 0 1,G x)
  rw [hNum,hDen,mul_div_mul_left _ _ (Real.exp_ne_zero _)]

theorem exists_integral_crossoverCirclePalmTail_middle_le :
    ∃ c C : ℝ, 0<c ∧ 0≤C ∧ ∀ {T b : ℝ}, 2≤T → 0≤b → ∀ p q : A,
      1/4≤(crossoverRankOneMarkTimeIco (q-p):ℝ) →
      (crossoverRankOneMarkTimeIco (q-p):ℝ)≤3/4 →
      (∫ f : P,crossoverCirclePalmTail T b f p q
        ∂(crossoverBrownianBridgePathLaw T:Measure P)) ≤ C*Real.exp (-c*T*b) := by
  obtain ⟨c,C,hc,hC,h⟩ := exists_integral_crossoverAnchoredPalmTail_le
  refine ⟨c,C,hc,hC,?_⟩
  intro T b hT hb p q hs₀ hs₁
  let μ := (crossoverBrownianBridgePathLaw T:Measure P)
  let L := crossoverReanchorBridge (crossoverRankOneMarkTimeIco p)
  let s := (crossoverRankOneMarkTimeIco (q-p):ℝ)
  have hEq : (fun f : P ↦ crossoverCirclePalmTail T b f p q)=ᵐ[μ]
      fun f ↦ crossoverAnchoredPalmTail T s b (L f) := by
    filter_upwards [ae_crossoverBrownianBridgePathLaw_periodic T] with f hf
    exact crossoverCirclePalmTail_eq_anchored T b hb f hf p q
  have hMap := congrArg ProbabilityMeasure.toMeasure
    (map_crossoverBrownianBridgePathLaw_reanchor (by linarith : 0≤T) _
      (crossoverRankOneMarkTimeIco_lt_one p))
  rw [ProbabilityMeasure.toMeasure_map] at hMap
  rw [integral_congr_ae hEq,← integral_map L.continuous.measurable.aemeasurable
    (measurable_crossoverAnchoredPalmTail T s b).aestronglyMeasurable,hMap]
  exact h hT hb hs₀ hs₁

end NHBandPoisson
