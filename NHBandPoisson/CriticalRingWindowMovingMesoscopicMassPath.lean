module

public import NHBandPoisson.CriticalRingMesoscopicCircleReadout

/-! The physical mesoscopic Brownian mass path can start at moving
sites of the ring, with limiting amplitude given by the profile at
the limiting circle location. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "Profile" => C(UnitAddCircle, ℝ)
local notation "Segment" => C(unitInterval, ℝ)

theorem circleMassBrownianZoomLimitLaw_map_translate (P : ProbabilityMeasure Profile)
    (u : UnitAddCircle) (hP : P.map (circleMassTranslate u) = P) :
    (circleMassBrownianZoomLimitLaw P 1 0).map (Prod.map (circleMassTranslate (-u)) id) =
      circleMassBrownianZoomLimitLaw P 1 u := by
  let B := criticalRingLocalBrownianLaw
  let A := circleMassTranslate u
  let F := Prod.map A (id : Segment → Segment)
  let K := Prod.map (circleMassTranslate (-u)) (id : Segment → Segment)
  let G (v : UnitAddCircle) := circleMassBrownianZoomReadout 1 v
  have hA : Measurable A := (continuous_circleMassTranslate _).measurable
  have hF : Measurable F := hA.prodMap measurable_id
  have hK : Measurable K := (continuous_circleMassTranslate _).measurable.prodMap measurable_id
  have hG (v : UnitAddCircle) : Measurable (G v) := (continuous_circleMassBrownianZoomReadout _ _).measurable
  have hProd := ProbabilityMeasure.map_prod_map P B hA measurable_id
  rw [show P.map A = P from hP,show B.map id = B from ProbabilityMeasure.toMeasure_injective Measure.map_id] at hProd
  have hProd' : ((P.prod B : ProbabilityMeasure (Profile × Segment)) : Measure (Profile × Segment)).map F =
      (P.prod B : Measure (Profile × Segment)) := (congrArg ProbabilityMeasure.toMeasure hProd).symm
  have hRead : K ∘ G 0 ∘ F = G u := by
    funext p
    have hInv : circleMassTranslate (-u) (A p.1) = p.1 := by
      ext s
      change p.1 (s+(-u)+u) = p.1 s
      rw [add_assoc,neg_add_cancel,add_zero]
    change (circleMassTranslate (-u) (A p.1),(1*p.1 (0+u)) • p.2) =
      (p.1,(1*p.1 u) • p.2)
    rw [hInv,zero_add]
  apply ProbabilityMeasure.toMeasure_injective
  change (((P.prod B : Measure (Profile × Segment)).map (G 0)).map K) =
    (P.prod B : Measure (Profile × Segment)).map (G u)
  nth_rw 1 [← hProd']
  rw [Measure.map_map (hG 0) hF,Measure.map_map hK ((hG 0).comp hF),hRead]

set_option maxHeartbeats 14500000 in
theorem tendsto_circleRingMesoscopicMassJointLaw_of_profileLimit
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 < A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : ℕ → Bool) (b : ∀ n, Fin (k n+1)) (hb : ∀ n, 0 < (b n).val)
    (hBlock : Tendsto (fun n ↦ (b n).val) atTop atTop)
    (hRate : Tendsto (fun n ↦ ((b n).val:ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0)) 
    {Q : ProbabilityMeasure Segment}
    (hQ : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n))
      atTop (𝓝 Q)) 
    (i : ∀ n, Fin (k n+1)) (u : UnitAddCircle)
    (hSite : Tendsto (fun n ↦ (blockCoordinate (i n):UnitAddCircle)) atTop (𝓝 u)) :
    Tendsto (fun n ↦ circleRingMesoscopicMassJointLaw
      ((ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n)).map ringPeriodicPath)
      ((m n+2:ℕ):ℝ) (b n) (blockCoordinate (i n):UnitAddCircle))
      atTop (𝓝 (circleMassBrownianZoomLimitLaw (Q.map ringPeriodicPath) 1 u)) := by
  let P (n : ℕ) := (ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n)).map ringPeriodicPath
  let R := Q.map ringPeriodicPath
  let A (n : ℕ) := (blockCoordinate (i n):UnitAddCircle)
  have hP : Tendsto P atTop (𝓝 R) :=
    (ProbabilityMeasure.continuous_map continuous_ringPeriodicPath).continuousAt.tendsto.comp hQ
  have hRotate : ∀ᶠ n in atTop, (P n).map (circleMassTranslate (A n)) = P n :=
    hCount.mono fun n hn ↦ ringWindowFiniteCircleMassLaw_map_translate
      (m n) (k n) (hk n) (left n) (hU n) (fun z hz ↦ (hSub n z hz).trans (hr' n)) hn (i n)
  have hStat : R.map (circleMassTranslate u) = R := by
    have h := tendsto_probabilityMeasure_map_of_varying_readout hP (fun n ↦ circleMassTranslate (A n))
      (fun n ↦ (continuous_circleMassTranslate _).measurable) (circleMassTranslate u)
      (continuous_circleMassTranslate u) (by
        intro ξ hξ f g hf
        exact continuous_circleMassTranslate_joint.continuousAt.tendsto.comp
          ((hSite.comp hξ).prodMk_nhds hf))
    exact tendsto_nhds_unique (h.congr' hRotate) hP
  have hMass := tendsto_ringWindowMassMesoscopicPathProbability_of_profileLimit
    m k hk hWidth hA₀ hA hLower hUpper r hr hr' hRadius U hU hSub hCount left b hb hBlock hRate hQ
  let J := Prod.map ringPeriodicPath (id : Segment → Segment)
  have hJ : Continuous J := continuous_ringPeriodicPath.prodMap continuous_id
  have h := (ProbabilityMeasure.continuous_map hJ).continuousAt.tendsto.comp hMass
  have hLoop : ∀ᵐ f ∂(Q : Measure Segment), f 1 = f 0 :=
    ae_mem_closed_of_tendsto_probabilityMeasure
      (isClosed_eq (continuous_eval_const (1:unitInterval)) (continuous_eval_const (0:unitInterval))) hQ
      (fun n ↦ ae_ringWindowScaledMassProbability_one_eq_zero (k n) (left n) (U n))
  rw [map_ringMesoscopicMass_limit_periodic Q hLoop] at h
  have hBase : Tendsto (fun n ↦ circleRingMesoscopicMassJointLaw (P n) ((m n+2:ℕ):ℝ) (b n) 0)
      atTop (𝓝 (circleMassBrownianZoomLimitLaw R 1 0)) :=
    h.congr fun n ↦ ringWindowMassMesoscopicPathProbability_map_periodic (k n) (left n) (U n) (b n)
  let K (n : ℕ) := Prod.map (circleMassTranslate (-A n)) (id : Segment → Segment)
  let K₀ := Prod.map (circleMassTranslate (-u)) (id : Segment → Segment)
  have hK (n : ℕ) : Continuous (K n) := (continuous_circleMassTranslate _).prodMap continuous_id
  have hK₀ : Continuous K₀ := (continuous_circleMassTranslate _).prodMap continuous_id
  have hMove := tendsto_probabilityMeasure_map_of_varying_readout hBase K
    (fun n ↦ (hK n).measurable) K₀ hK₀ (by
      intro ξ hξ p q hp
      have hp₁ := continuous_fst.continuousAt.tendsto.comp hp
      have hp₂ := continuous_snd.continuousAt.tendsto.comp hp
      have hZ := continuous_circleMassTranslate_joint.continuousAt.tendsto.comp
        (((hSite.neg).comp hξ).prodMk_nhds hp₁)
      exact hZ.prodMk_nhds hp₂)
  rw [circleMassBrownianZoomLimitLaw_map_translate R u hStat] at hMove
  refine hMove.congr' (hRotate.mono fun n hn ↦ ?_)
  exact circleRingMesoscopicMassJointLaw_map_translate
    (P n) ((m n+2:ℕ):ℝ) (b n) (A n) hn

end NHBandPoisson
