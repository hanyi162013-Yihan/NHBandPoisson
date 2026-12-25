module

public import NHBandPoisson.CriticalRingGridZoomDiagonal

/-! The sampled local curves are exact observables of the physical
block-mass vector. Along a diagonal of arcs and dyadic grids they have
the same Brownian limit as the continuum local profiles. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "Profile" => C(UnitAddCircle, ℝ)
local notation "Segment" => C(unitInterval, ℝ)

def criticalRingGridMassVectorZoom (L : ℕ) [NeZero L] (j : ℕ) (x : Fin L → ℝ) :
    Segment × Segment :=
  let c := Real.sqrt (criticalRingZoomRadius j:ℝ)
  let b := criticalRingZoomGridSite L j
  (unitDyadicGridInterpolateCLM j (fun i ↦ (x (b i)-x 0)/c),
    unitDyadicGridInterpolateCLM j (fun i ↦ (x (-b i)-x 0)/c))

theorem continuous_criticalRingGridMassVectorZoom (L : ℕ) [NeZero L] (j : ℕ) :
    Continuous (criticalRingGridMassVectorZoom L j) := by
  have h (b : Fin (2^j+1) → Fin L) : Continuous (fun x : Fin L → ℝ ↦
      unitDyadicGridInterpolateCLM j (fun i ↦ (x (b i)-x 0)/Real.sqrt (criticalRingZoomRadius j:ℝ))) :=
    (unitDyadicGridInterpolateCLM j).continuous.comp (continuous_pi fun i ↦
      ((continuous_apply (b i)).sub (continuous_apply (0:Fin L))).div_const _)
  exact (h (criticalRingZoomGridSite L j)).prodMk (h (fun i ↦ -criticalRingZoomGridSite L j i))

theorem criticalRingGridZoomPath_eq_vectorZoom (L : ℕ) [NeZero L] (j : ℕ) (f : Profile) :
    criticalRingGridZoomPath L j f =
      criticalRingGridMassVectorZoom L j (fun i ↦ f (blockCoordinate i : UnitAddCircle)) := by
  have hz : (blockCoordinate (0:Fin L):UnitAddCircle) = 0 := by simp [blockCoordinate]
  unfold criticalRingGridZoomPath criticalRingGridMassVectorZoom dyadicMassIncrementReadout
  simp only [hz,coe_blockCoordinate_neg]

def ringWindowCriticalRingGridZoomLaw (W k : ℕ) (left : Bool) (U : Set ℂ) (j : ℕ) :
    ProbabilityMeasure (Profile × (Segment × Segment)) :=
  criticalRingGridZoomLaw ((ringWindowScaledMassProbability (W := W) k left U).map ringPeriodicPath) (k+1) j

theorem ringWindowCriticalRingGridZoomLaw_map_snd (m k : ℕ) (hk : 4 ≤ k+1) (left : Bool)
    {U : Set ℂ} (hU : MeasurableSet U) (hBulk : ∀ z ∈ U, ‖z‖ ≤ 1)
    (hCount : 0 < (expectedSpectrum (matrixLaw (m+2) (k+1))).real U) (j : ℕ) :
    (ringWindowCriticalRingGridZoomLaw (m+2) k left U j).map Prod.snd =
      (ringWindowPhysicalBlockMassProbability (m+2) (k+1) left U).map
        (criticalRingGridMassVectorZoom (k+1) j) := by
  let L := k+1
  let : NeZero L := ⟨Nat.succ_ne_zero _⟩
  let R := ringWindowScaledMassProbability (W := m+2) k left U
  let P := R.map ringPeriodicPath
  let F (f : Profile) := (f,criticalRingGridZoomPath L j f)
  let A (f : Profile) (i : Fin L) := f (blockCoordinate i : UnitAddCircle)
  let G := criticalRingGridMassVectorZoom L j
  let Q := ringWindowPhysicalBlockMassProbability (m+2) L left U
  have hF : Measurable F := (continuous_id.prodMk (continuous_criticalRingGridZoomPath L j)).measurable
  have hA : Measurable A := measurable_pi_iff.mpr fun _ ↦ (continuous_eval_const _).measurable
  have hG : Measurable G := (continuous_criticalRingGridMassVectorZoom L j).measurable
  have hRead : Prod.snd ∘ F = G ∘ A := funext fun f ↦ criticalRingGridZoomPath_eq_vectorZoom L j f
  have hP : (P : Measure Profile).map A = (Q : Measure (Fin L → ℝ)) := by
    have hE := congrArg ProbabilityMeasure.toMeasure (ringWindowScaledMassProbability_map_gridEval m k hk left
      hU hBulk hCount (id : Fin L → Fin L))
    change (R : Measure C(unitInterval, ℝ)).map (A ∘ ringPeriodicPath) = (Q : Measure (Fin L → ℝ)).map id at hE
    change ((R : Measure C(unitInterval, ℝ)).map ringPeriodicPath).map A = _
    rw [Measure.map_map hA continuous_ringPeriodicPath.measurable,hE,Measure.map_id]
  apply ProbabilityMeasure.toMeasure_injective
  change ((P : Measure Profile).map F).map Prod.snd = (Q : Measure (Fin L → ℝ)).map G
  rw [Measure.map_map measurable_snd hF,hRead,← Measure.map_map hG hA,hP]

theorem exists_ringWindowCriticalRingGridZoomLaw_diagonal_of_critical_weakLimit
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
      atTop (𝓝 R)) :
    let B := centeredCircleMassZoomLimitLaw (R.map ringPeriodicPath) (Real.sqrt ρ) 0
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧
      Tendsto (fun n ↦ (criticalRingZoomRadius (j n):ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(criticalRingZoomRadius (j n):ℝ)/(2:ℝ)^(j n)) atTop atTop ∧
      Tendsto (fun n ↦ ringWindowCriticalRingGridZoomLaw (m n+2) (k n) left (U n) (j n)) atTop (𝓝 B) ∧
      Tendsto (fun n ↦ (ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) left (U n)).map
        (criticalRingGridMassVectorZoom (k n+1) (j n))) atTop (𝓝 (B.map Prod.snd)) := by
  intro B
  let L (n : ℕ) := k n+1
  let : ∀ n, NeZero (L n) := fun n ↦ ⟨Nat.succ_ne_zero (k n)⟩
  let P (n : ℕ) := (ringWindowScaledMassProbability (W := m n+2) (k n) left (U n)).map ringPeriodicPath
  have hP := (ProbabilityMeasure.continuous_map continuous_ringPeriodicPath).continuousAt.tendsto.comp hWeak
  have hLen : Tendsto L atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hK
  have hQ := tendsto_ringWindow_centeredCircleMassZoom_of_critical_weakLimit m k hk hK hWidth
    hρ hRatio r hr hr' hRadius left U hU hSub hCount hWeak 0
  obtain ⟨j,hj,hj₀,hjG,hjT⟩ :=
    exists_tendsto_criticalRingGridZoomLaw_diagonal L hLen P hP (Real.sqrt ρ) hQ
  refine ⟨j,hj,hj₀,hjG,hjT,?_⟩
  have h := (ProbabilityMeasure.continuous_map continuous_snd).continuousAt.tendsto.comp hjT
  refine h.congr' ?_
  filter_upwards [hCount] with n hn
  exact ringWindowCriticalRingGridZoomLaw_map_snd (m n) (k n) (hk n) left (hU n)
    (fun z hz ↦ (hSub n z hz).trans (hr' n)) hn (j n)

end NHBandPoisson
