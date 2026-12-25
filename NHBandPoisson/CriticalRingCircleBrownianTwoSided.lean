module

public import NHBandPoisson.CriticalRingCircleBrownianZoom
public import NHBandPoisson.CriticalRingBrownianMidpointSplit
public import NHBandPoisson.WeakObservationMovingReadout

/-! The two short segments on either side of the same site converge
jointly. Their Brownian noises are independent even with the full
limiting profile retained in the observation. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "Profile" => C(UnitAddCircle, ℝ)
local notation "Segment" => C(unitInterval, ℝ)

theorem continuous_circleMassTranslate_joint :
    Continuous (fun p : UnitAddCircle × Profile ↦ circleMassTranslate p.1 p.2) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous (fun p : (UnitAddCircle × Profile) × UnitAddCircle ↦ p.1.2 (p.2+p.1.1))
  exact continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
    (continuous_snd.add (continuous_fst.comp continuous_fst)))

def centeredCircleMassZoomJointLaw (P : ProbabilityMeasure Profile) (t : UnitAddCircle) (h : ℝ) :
    ProbabilityMeasure (Profile × (Segment × Segment)) :=
  P.map (fun f ↦ (f,circleMassBrownianZoomPath t h f,circleMassBrownianZoomPath t (-h) f))

def centeredCircleMassZoomLimitLaw (P : ProbabilityMeasure Profile) (a : ℝ) (t : UnitAddCircle) :
    ProbabilityMeasure (Profile × (Segment × Segment)) :=
  (P.prod (criticalRingLocalBrownianLaw.prod criticalRingLocalBrownianLaw)).map
    (fun p ↦ (p.1,(a*p.1 t) • p.2.1,(a*p.1 t) • p.2.2))

def circleMassZoomSplit (p : Profile × Segment) : Profile × (Segment × Segment) :=
  (p.1,brownianMidpointBranch true p.2,brownianMidpointBranch false p.2)

theorem continuous_circleMassZoomSplit : Continuous circleMassZoomSplit :=
  continuous_fst.prodMk (((brownianMidpointBranch true).continuous.comp continuous_snd).prodMk
    ((brownianMidpointBranch false).continuous.comp continuous_snd))

theorem branch_circleMassBrownianZoomPath (t : UnitAddCircle) {h : ℝ} (hh : 0 < h)
    (forward : Bool) (f : Profile) :
    brownianMidpointBranch forward (circleMassBrownianZoomPath (t+((-h:ℝ):UnitAddCircle)) (2*h) f) =
      circleMassBrownianZoomPath t (if forward then h else -h) f := by
  ext s
  let c (r : ℝ) := (r:UnitAddCircle)
  let E (v : unitInterval) := f ((t+c (-h))+c (2*h*(v:ℝ)))
  let Z := circleMassBrownianZoomPath (t+c (-h)) (2*h) f
  let r := if forward then h else -h
  have hE (v : unitInterval) : Z v = (Real.sqrt |2*h|)⁻¹*(E v-f (t+c (-h))) := rfl
  have hMid : E unitIntervalMidpoint = f t := by
    change f ((t+c (-h))+c (2*h*(1/2))) = f t
    unfold c
    rw [add_assoc,← AddCircle.coe_add,show -h+2*h*(1/2) = 0 by ring,AddCircle.coe_zero,add_zero]
  have hTime : E (unitIntervalMidpointBranchTime forward s) = f (t+c (r*(s:ℝ))) := by
    have he : -h+2*h*(unitIntervalMidpointBranchTime forward s:ℝ) = r*(s:ℝ) := by
      cases forward <;> simp only [r,Bool.false_eq_true,ite_false,ite_true,
        unitIntervalMidpointBranchTime_true,unitIntervalMidpointBranchTime_false] <;> ring
    change f ((t+c (-h))+c (2*h*(unitIntervalMidpointBranchTime forward s:ℝ))) = _
    unfold c
    rw [add_assoc,← AddCircle.coe_add,he]
  have hr : |r| = h := by cases forward <;> simp [r,abs_of_pos hh]
  change brownianMidpointBranch forward Z s = (Real.sqrt |r|)⁻¹*(f (t+c (r*(s:ℝ)))-f t)
  rw [brownianMidpointBranch_apply,hE,hE,hMid,hTime,hr,abs_of_pos (by positivity : 0 < 2*h),
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  field_simp [(Real.sqrt_pos.mpr hh).ne',(Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne']
  ring

theorem map_circleMassZoomSplit_jointLaw (P : ProbabilityMeasure Profile)
    (t : UnitAddCircle) {h : ℝ} (hh : 0 < h) :
    (circleMassBrownianZoomJointLaw P (t+((-h:ℝ):UnitAddCircle)) (2*h)).map circleMassZoomSplit =
      centeredCircleMassZoomJointLaw P t h := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [circleMassBrownianZoomJointLaw,centeredCircleMassZoomJointLaw,ProbabilityMeasure.toMeasure_map]
  have hF : Measurable (fun f : Profile ↦ (f,circleMassBrownianZoomPath (t+((-h:ℝ):UnitAddCircle)) (2*h) f)) :=
    (continuous_id.prodMk (continuous_circleMassBrownianZoomPath _ _)).measurable
  rw [Measure.map_map continuous_circleMassZoomSplit.measurable hF]
  congr 1
  funext f
  unfold circleMassZoomSplit
  simp only [Function.comp_apply,branch_circleMassBrownianZoomPath t hh,ite_true,Bool.false_eq_true,ite_false]

theorem map_circleMassZoomSplit_limitLaw (P : ProbabilityMeasure Profile) (a : ℝ) (t : UnitAddCircle) :
    (circleMassBrownianZoomLimitLaw P a t).map circleMassZoomSplit = centeredCircleMassZoomLimitLaw P a t := by
  let T (f : Segment) := (brownianMidpointBranch true f,brownianMidpointBranch false f)
  let S := criticalRingLocalBrownianLaw
  let D (p : Profile × (Segment × Segment)) := (p.1,(a*p.1 t) • p.2.1,(a*p.1 t) • p.2.2)
  have hT : Measurable T := ((brownianMidpointBranch true).continuous.prodMk
    (brownianMidpointBranch false).continuous).measurable
  have hD : Measurable D := by
    have hm : Measurable (fun p : Profile × (Segment × Segment) ↦ a*p.1 t) :=
      (((continuous_eval_const t).comp continuous_fst).const_mul a).measurable
    exact measurable_fst.prodMk ((hm.smul (measurable_fst.comp measurable_snd)).prodMk
      (hm.smul (measurable_snd.comp measurable_snd)))
  have hProd := ProbabilityMeasure.map_prod_map P S measurable_id hT
  have hId : P.map id = P := ProbabilityMeasure.toMeasure_injective Measure.map_id
  rw [hId,show S.map T = S.prod S from map_brownianMidpointBranches] at hProd
  change ((P.prod S).map (circleMassBrownianZoomReadout a t)).map circleMassZoomSplit =
    (P.prod (S.prod S)).map D
  rw [hProd]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map continuous_circleMassZoomSplit.measurable (continuous_circleMassBrownianZoomReadout a t).measurable,
    Measure.map_map hD (measurable_id.prodMap hT)]
  congr 1
  funext p
  change (p.1,brownianMidpointBranch true ((a*p.1 t) • p.2),brownianMidpointBranch false ((a*p.1 t) • p.2)) =
    (p.1,(a*p.1 t) • brownianMidpointBranch true p.2,(a*p.1 t) • brownianMidpointBranch false p.2)
  rw [map_smul,map_smul]

theorem tendsto_circleMassBrownianZoom_moving_start
    (P : ProbabilityMeasure Profile) (a : ℝ) (t : UnitAddCircle)
    (hStat : ∀ u : UnitAddCircle, P.map (circleMassTranslate u) = P)
    (hT : Tendsto (circleMassBrownianZoomJointLaw P t) (𝓝[≠] (0:ℝ))
      (𝓝 (circleMassBrownianZoomLimitLaw P a t))) :
    Tendsto (fun h : ℝ ↦ circleMassBrownianZoomJointLaw P (t+((-h:ℝ):UnitAddCircle)) (2*h))
      (𝓝[>] (0:ℝ)) (𝓝 (circleMassBrownianZoomLimitLaw P a t)) := by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro u hu
  let S := circleMassBrownianZoomLimitLaw P a t
  have hu₀ := (tendsto_nhdsWithin_iff.mp hu).1
  have hU : Tendsto (fun n ↦ 2*u n) atTop (𝓝[≠] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [mul_zero] using hu₀.const_mul (2:ℝ),?_⟩
    filter_upwards [(tendsto_nhdsWithin_iff.mp hu).2] with n hn
    change 2*u n ∉ ({0}:Set ℝ)
    simpa only [Set.mem_singleton_iff] using mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (ne_of_gt hn)
  have hLaw := hT.comp hU
  let H (n : ℕ) := Prod.map (circleMassTranslate (u n:UnitAddCircle)) (id : Segment → Segment)
  have hH (n : ℕ) : Measurable (H n) :=
    ((continuous_circleMassTranslate (u n:UnitAddCircle)).prodMap continuous_id).measurable
  have hRead (p : Profile × Segment) (q : ℕ → Profile × Segment) (hq : Tendsto q atTop (𝓝 p)) :
      Tendsto (fun n ↦ H n (q n)) atTop (𝓝 (id p)) := by
    have hz : Tendsto (fun n ↦ (u n:UnitAddCircle)) atTop (𝓝 0) := by
      have hc : Continuous (fun x : ℝ ↦ (x:UnitAddCircle)) := AddCircle.continuous_mk' (1:ℝ)
      have hC : Tendsto (fun n ↦ (u n:UnitAddCircle)) atTop (𝓝 (((0:ℝ):UnitAddCircle))) :=
        (hc.tendsto (0:ℝ)).comp hu₀
      rwa [AddCircle.coe_zero] at hC
    have hF : Tendsto (fun n ↦ (q n).1) atTop (𝓝 p.1) := continuous_fst.continuousAt.tendsto.comp hq
    have hS : Tendsto (fun n ↦ (q n).2) atTop (𝓝 p.2) := continuous_snd.continuousAt.tendsto.comp hq
    have h := continuous_circleMassTranslate_joint.continuousAt.tendsto.comp (hz.prodMk_nhds hF)
    have h0 : circleMassTranslate 0 p.1 = p.1 := by ext s; change p.1 (s+0) = p.1 s; rw [add_zero]
    change Tendsto (fun n ↦ circleMassTranslate (u n:UnitAddCircle) (q n).1) atTop
      (𝓝 (circleMassTranslate 0 p.1)) at h
    rw [h0] at h
    exact h.prodMk_nhds hS
  have h := tendsto_probabilityMeasure_map_of_ae_movingReadout _ S hH measurable_id hLaw
    (ae_of_all _ hRead)
  rw [show S.map id = S from ProbabilityMeasure.toMeasure_injective Measure.map_id] at h
  refine h.congr fun n ↦ ?_
  let z := (u n:UnitAddCircle)
  have hA := (continuous_circleMassTranslate (-z)).measurable
  have hK := (continuous_circleMassTranslate z).measurable
  have hInv (f : Profile) : circleMassTranslate z (circleMassTranslate (-z) f) = f := by
    ext s
    change f ((s+z)+(-z)) = f s
    rw [add_assoc,add_neg_cancel,add_zero]
  apply map_circleMassBrownianZoomJointLaw_symmetry P t (t+((-u n:ℝ):UnitAddCircle))
    (2*u n) (2*u n) hA hK (hStat (-z)) hInv
  intro f
  ext s
  let v := ((2*u n*(s:ℝ):ℝ):UnitAddCircle)
  change (Real.sqrt |2*u n|)⁻¹*(f ((t+v)+(-z))-f (t+(-z))) =
    (Real.sqrt |2*u n|)⁻¹*(f ((t+((-u n:ℝ):UnitAddCircle))+v)-f (t+((-u n:ℝ):UnitAddCircle)))
  rw [AddCircle.coe_neg,add_right_comm t v (-z)]

theorem tendsto_centeredCircleMassZoom_of_stationary
    (P : ProbabilityMeasure Profile) (a : ℝ) (t : UnitAddCircle)
    (hStat : ∀ u : UnitAddCircle, P.map (circleMassTranslate u) = P)
    (hT : Tendsto (circleMassBrownianZoomJointLaw P t) (𝓝[≠] (0:ℝ))
      (𝓝 (circleMassBrownianZoomLimitLaw P a t))) :
    Tendsto (centeredCircleMassZoomJointLaw P t) (𝓝[>] (0:ℝ))
      (𝓝 (centeredCircleMassZoomLimitLaw P a t)) := by
  have h := (ProbabilityMeasure.continuous_map continuous_circleMassZoomSplit).continuousAt.tendsto.comp
    (tendsto_circleMassBrownianZoom_moving_start P a t hStat hT)
  rw [map_circleMassZoomSplit_limitLaw] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := (0:ℝ))] with r hr
  exact map_circleMassZoomSplit_jointLaw P t hr

theorem tendsto_ringWindow_centeredCircleMassZoom_of_critical_weakLimit
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hRatio : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 ρ))
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (left : Bool) (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hWeak : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) left (U n))
      atTop (𝓝 R)) (t : UnitAddCircle) :
    Tendsto (centeredCircleMassZoomJointLaw (R.map ringPeriodicPath) t) (𝓝[>] (0:ℝ))
      (𝓝 (centeredCircleMassZoomLimitLaw (R.map ringPeriodicPath) (Real.sqrt ρ) t)) := by
  have hBulk : ∀ᶠ n in atTop, ∀ z ∈ U n, ‖z‖ ≤ 1 :=
    Eventually.of_forall fun n z hz ↦ (hSub n z hz).trans (hr' n)
  exact tendsto_centeredCircleMassZoom_of_stationary _ _ t
    (ringWindowScaledMassProbability_weakLimit_circleLaw_translate m k hk hK left U hU hBulk hCount hWeak)
    (tendsto_ringWindow_circleMassBrownianZoom_of_critical_weakLimit m k hk hK hWidth hρ hRatio
      r hr hr' hRadius left U hU hSub hCount hWeak t)

end NHBandPoisson
