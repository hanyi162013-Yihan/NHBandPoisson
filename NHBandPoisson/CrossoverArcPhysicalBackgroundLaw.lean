module

public import NHBandPoisson.CrossoverArcCenteredRadialCancellation
public import NHBandPoisson.CrossoverArcCenterIntensityNormalization

/-! Joint weak limit of the actual centered background likelihood and its
two physical paths on the Gaussian innovation space, for each winding. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "I" => (ℝ×P)×(ℝ×P)
local notation "O" => ℂ × ℂ × ℂ × (P×P)
local notation "Ω[" l "]" => (Fin (l+1)→ℝ) × (Fin (l+1)→ℝ)

def crossoverArcPhysicalBackgroundPathPair {l : ℕ} (k : ℕ) (m : ℤ) (x : Ω[l]) : ℂ×(P×P) :=
  let W := (k+1:ℝ)
  (crossoverArcCenteredCompanionReferenceLikelihood k m (crossoverRankOneFreeReferenceCoordinates 0 W x),
   crossoverRankOneReferencePathPair 0 W m x)

theorem measurable_crossoverArcPhysicalBackgroundPathPair {l : ℕ} (hl : 3≤l+1) (k : ℕ) (m : ℤ) :
    Measurable (crossoverArcPhysicalBackgroundPathPair (l:=l) k m) :=
  ((measurable_crossoverArcCenteredCompanionReferenceLikelihood hl k m).comp
    (continuous_crossoverRankOneFreeReferenceCoordinates 0 _).measurable).prodMk
      (continuous_crossoverRankOneReferencePathPair 0 _ m).measurable

theorem exists_tendsto_crossoverArcPhysicalBackground_jointLaw_withIntensity
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ)) :
    let q : Icc (0:ℝ) (1-1) := ⟨0,by norm_num,by norm_num⟩
    let G := (zeroMeanGaussianLaw (crossoverScalarCubicVariance zero_lt_one le_rfl q)).map
      (fun z : ℝ ↦ Real.sqrt τ*z)
    let B := crossoverBrownianBridgePathLaw (3*τ/2)
    let z := crossoverReferenceLowerAngularLimit 0 τ
    ∃ c : ℝ, 0<c ∧
      Tendsto (fun n ↦ crossoverArcCenterIntensityRatio (l n) (k n)) atTop (𝓝 (Real.exp z*c)) ∧ ∀ m : ℤ,
      let Bm := B.map (fun f : P ↦ f+crossoverWindingPath m)
      let D := (G.prod B).prod (G.prod Bm)
      Tendsto (fun n ↦ ((crossoverRankOneInnovationLaw (l n)).prod (crossoverRankOneInnovationLaw (l n))).map
        (crossoverArcPhysicalBackgroundPathPair (k n) m)) atTop
        (𝓝 (D.map (fun x : I ↦
          (Complex.exp (-(x.1.1:ℂ)+Complex.I*(x.2.1:ℂ)+(z:ℂ))*((-1:ℂ)^m*(c:ℂ)),x.1.2,x.2.2)))) := by
  intro q G B z
  have hbulk : (1:ℝ)≤1-‖(0:ℂ)‖^2 := by norm_num
  have hAsp : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((k n+1:ℕ):ℝ)) atTop (𝓝 τ) := by simpa using hRatio
  obtain ⟨c,hc,H,hMass⟩ := exists_crossoverArcCenterIntensityRatio_regularLikelihood hτ l k hl hk hLen hRatio
  refine ⟨c,hc,hMass,?_⟩
  intro m Bm D
  let ν n := (crossoverRankOneInnovationLaw (l n)).prod (crossoverRankOneInnovationLaw (l n))
  let U n := crossoverRankOneRegularLikelihoodReadout (l:=l n) (k n) 0 m
  let L := crossoverRankOneRegularLimitReadout z ((-1:ℂ)^m*(c:ℂ))
  let p (x : O) := (Complex.exp x.1*x.2.1,x.2.2.2)
  have hp : Continuous p := ((Complex.continuous_exp.comp continuous_fst).mul continuous_snd.fst).prodMk continuous_snd.snd.snd
  have hU n : Measurable (U n) := measurable_crossoverRankOneRegularLikelihoodReadout (hLen n) _ _ _
  have hL : Continuous L := by
    have hpath : Continuous (fun x : I ↦ (x.1.2,x.2.2)) := continuous_fst.snd.prodMk continuous_snd.snd
    have hlog : Continuous (fun x : I ↦ -(x.1.1:ℂ)+Complex.I*(x.2.1:ℂ)+(z:ℂ)) := by fun_prop
    exact hlog.prodMk (continuous_const.prodMk (((continuous_crossoverSpatialOverlapReadout _).comp hpath).prodMk hpath))
  have hLaw : Tendsto (fun n ↦ (ν n).map (U n)) atTop (𝓝 (D.map L)) := by
    simpa only [ν,U,D,G,B,Bm,L,z,q,norm_zero,zero_pow (by decide : (2:ℕ)≠0),sub_zero,mul_one] using H m
  have hJoint : Tendsto (fun n ↦ (ν n).map (p ∘ U n)) atTop (𝓝 (D.map (p ∘ L))) := by
    have hh := (ProbabilityMeasure.continuous_map hp).continuousAt.tendsto.comp hLaw
    have hm {α : Type} [MeasurableSpace α] (μ : ProbabilityMeasure α) (f : α→O) (hf : Measurable f) :
        (μ.map f).map p=μ.map (p ∘ f) := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.toMeasure_map]
      exact Measure.map_map hp.measurable hf
    change Tendsto (fun n ↦ ((ν n).map (U n)).map p) atTop (𝓝 ((D.map L).map p)) at hh
    rw [hm _ L hL.measurable] at hh
    exact hh.congr (fun n ↦ hm _ _ (hU n))
  let Y n := crossoverArcPhysicalBackgroundPathPair (l:=l n) (k n) m
  apply tendsto_probabilityMeasure_map_of_coupling_tail ν (fun n ↦ hp.measurable.comp (hU n))
    (fun n ↦ measurable_crossoverArcPhysicalBackgroundPathPair (hLen n) _ _) hJoint
  intro e he
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_measureReal_crossoverRankOneRegularChartReference_compl zero_lt_one le_rfl zero_lt_one
      (fun _ ↦ (0:ℂ)) (Eventually.of_forall fun _ ↦ hbulk) l k hl hk hAsp m)
  filter_upwards with n
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx hy
  have hEq : Y n x=(p ∘ U n) x := by
    apply Prod.ext
    · exact crossoverArcCenteredCompanionReferenceLikelihood_on_regular (k n) m x le_rfl hy
    · simp only [Y,crossoverArcPhysicalBackgroundPathPair,p,U,Function.comp_apply,crossoverRankOneRegularLikelihoodReadout,
        norm_zero,zero_pow (by decide : (2:ℕ)≠0),Nat.cast_add_one]
  change e<dist (Y n x) ((p ∘ U n) x) at hx
  rw [hEq,dist_self] at hx
  exact (not_lt_of_ge he.le) hx

theorem exists_tendsto_crossoverArcPhysicalBackground_jointLaw
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ)) :
    let q : Icc (0:ℝ) (1-1) := ⟨0,by norm_num,by norm_num⟩
    let G := (zeroMeanGaussianLaw (crossoverScalarCubicVariance zero_lt_one le_rfl q)).map
      (fun z : ℝ ↦ Real.sqrt τ*z)
    let B := crossoverBrownianBridgePathLaw (3*τ/2)
    let z := crossoverReferenceLowerAngularLimit 0 τ
    ∃ c : ℝ, 0<c ∧ ∀ m : ℤ,
      let Bm := B.map (fun f : P ↦ f+crossoverWindingPath m)
      let D := (G.prod B).prod (G.prod Bm)
      Tendsto (fun n ↦ ((crossoverRankOneInnovationLaw (l n)).prod (crossoverRankOneInnovationLaw (l n))).map
        (crossoverArcPhysicalBackgroundPathPair (k n) m)) atTop
        (𝓝 (D.map (fun x : I ↦
          (Complex.exp (-(x.1.1:ℂ)+Complex.I*(x.2.1:ℂ)+(z:ℂ))*((-1:ℂ)^m*(c:ℂ)),x.1.2,x.2.2)))) := by
  obtain ⟨c,hc,_,H⟩ := exists_tendsto_crossoverArcPhysicalBackground_jointLaw_withIntensity hτ l k hl hk hLen hRatio
  exact ⟨c,hc,H⟩

end NHBandPoisson
