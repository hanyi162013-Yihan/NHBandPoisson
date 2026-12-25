module

public import NHBandPoisson.CrossoverCenterCanonicalLimit
public import NHBandPoisson.CrossoverRankTwoHeatEndpoints
public import NHBandPoisson.CrossoverCompactBridgeLoopSupport

/-! The one-entry, unsigned rank-two specialization of the critical hierarchy. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "A" => ComplexUnitary (Fin 2)
local notation "P" => C(unitInterval,EuclideanSpace ℂ (Fin 2×Fin 2))
local notation "X" => (C(unitInterval,Fin 2→ℝ)×C(unitInterval,Fin 2→Fin 2→ℂ))
local notation "I" => FlagLowerEntry 2→ℂ
local notation "Ω" => (A×I)×(P×X)
local notation "Ω₁" => (A × ℂ) × (P × X)

private instance : Unique (FlagLowerEntry 2) where
  default := ⟨0,1,by decide⟩
  uniq := by
    rintro ⟨i,j,h⟩
    have hi : i=0 := Fin.ext (by omega)
    have hj : j=1 := Fin.ext (by omega)
    subst i j
    rfl

theorem ae_crossoverCenterCompactBridge_basedLoop (k : ℕ) {T : ℝ} (hT : 0<T) :
    ∀ᵐ u ∂(crossoverCenterCompactBridge k hT:Measure
      C(unitInterval,EuclideanSpace ℂ (Fin (k+1)×Fin (k+1)))),
      u∈crossoverSourceCompactBasedLoopSet (k+1) := by
  obtain ⟨B,hB,hLoop,_⟩ := exists_crossoverCompactBridgeLoopLimit (k+1) (Nat.succ_pos k) hT
  have h := eq_of_crossoverCompactBridgeHasSchedules (k+1) hT
    (crossoverCenterCompactBridge_hasSchedules k hT) hB
  rw [h]
  exact hLoop

private theorem crossoverSourceCompactWindingSignTest_two_on_loop (u : P)
    (hu : u∈crossoverSourceCompactBasedLoopSet 2) :
    crossoverSourceCompactWindingSignTest 2 2 u=1 := by
  let p : CrossoverSourceCompactBasedLoop 2 := ⟨u,hu⟩
  change crossoverSourceCompactWindingSignTest 2 2 p.val=1
  rw [crossoverSourceCompactWindingSignTest_apply,_root_.zpow_mul]
  norm_num

def crossoverCenterRankTwoIntegrand (τ : ℝ) (d : Fin 2→ℂ) (z : Ω₁) : ℂ :=
  let y : Ω := ((z.1.1,fun _ ↦ z.1.2),z.2)
  crossoverCenterContinuumSourceAt d y*crossoverCenterContinuumBorderAt τ d y

set_option maxHeartbeats 8500000 in
theorem crossoverCenterCanonicalLimit_rankTwo {τ : ℝ} (hτ : 0<τ) (d : Fin 2→ℂ) :
    let T := τ/(2/3)
    let hT : 0<T := div_pos hτ (by norm_num)
    let B := crossoverCenterCompactBridge 1 hT
    let F := crossoverCholeskyEndpointBridge hT (fun _ ↦ 0) 1 (crossoverCholeskyEndpointZero 1)
    let μ := ((complexUnitaryHaar (Fin 2)).prod
      (ENNReal.ofReal Real.pi⁻¹ • (volume : Measure ℂ))).prod ((B:Measure P).prod (F:Measure X))
    Integrable (crossoverCenterRankTwoIntegrand τ d) μ ∧
      crossoverCenterCanonicalLimit 1 hτ d =
        ((T^2/(2*Real.pi)*crossoverRankTwoHeatSum T:ℝ):ℂ) *
          ∫ z,crossoverCenterRankTwoIntegrand τ d z ∂μ := by
  intro T hT B F μ
  obtain ⟨L,hL,hRatio⟩ := crossoverCenterCanonicalLimit_aspectSchedule 1 hτ
  obtain ⟨hInt,_,_⟩ := crossoverCenterCanonicalLimit_convergence 1 L id hL tendsto_id hτ hRatio
  let η := (ENNReal.ofReal Real.pi⁻¹)^Fintype.card (FlagLowerEntry 2) • (volume:Measure I)
  let ν := ((complexUnitaryHaar (Fin 2)).prod η).prod ((B:Measure P).prod (F:Measure X))
  let E : Ω₁≃ᵐΩ := (MeasurableEquiv.refl A).prodCongr
    (MeasurableEquiv.piUnique (fun _ : FlagLowerEntry 2 ↦ ℂ)).symm |>.prodCongr (MeasurableEquiv.refl (P×X))
  have hStrict : MeasurePreserving (MeasurableEquiv.piUnique (fun _ : FlagLowerEntry 2 ↦ ℂ)).symm
      (ENNReal.ofReal Real.pi⁻¹ • (volume:Measure ℂ)) η := by
    unfold η
    rw [Fintype.card_unique,pow_one]
    exact (volume_preserving_piUnique (fun _ : FlagLowerEntry 2 ↦ ℂ)).symm.smul_measure _
  have hM : MeasurePreserving E μ ν :=
    ((MeasurePreserving.id _).prod hStrict).prod (MeasurePreserving.id _)
  have hSupport : ∀ᵐ z ∂ν,z.2.1∈crossoverSourceCompactBasedLoopSet 2 :=
    ((Measure.quasiMeasurePreserving_fst (μ:=(B:Measure P)) (ν:=(F:Measure X))).comp
      (Measure.quasiMeasurePreserving_snd (μ:=(complexUnitaryHaar (Fin 2)).prod η)
        (ν:=(B:Measure P).prod (F:Measure X)))).ae (ae_crossoverCenterCompactBridge_basedLoop 1 hT)
  let f (z : Ω) := crossoverCenterContinuumWindingSource d z*crossoverCenterContinuumBorderAt τ d z
  let g (z : Ω) := crossoverCenterContinuumSourceAt d z*crossoverCenterContinuumBorderAt τ d z
  have hEq : f=ᵐ[ν] g := by
    filter_upwards [hSupport] with z hz
    simp only [f,g,crossoverCenterContinuumWindingSource,crossoverSourceCompactWindingSignTest_two_on_loop _ hz,one_mul]
  have hg : Integrable g ν := (hInt d).congr hEq
  have hG : crossoverCenterRankTwoIntegrand τ d=g ∘ E := rfl
  refine ⟨hG ▸ hM.integrable_comp_of_integrable hg,?_⟩
  have hI : (∫ z,crossoverCenterRankTwoIntegrand τ d z ∂μ)=∫ z,g z ∂ν :=
    hG.symm ▸ hM.integral_comp E.measurableEmbedding g
  change crossoverCompactPrefactor 2 τ (ginibreFlatCompactVolumeConstant 2)*(∫ z,f z ∂ν)=_
  rw [ginibreFlatCompactVolumeConstant_two,crossoverCompactPrefactor_rankTwo τ hτ,
    integral_congr_ae hEq,hI]
  have hTime : crossoverBrownianTime τ=T := by unfold crossoverBrownianTime T; ring
  rw [hTime]

end NHBandPoisson
