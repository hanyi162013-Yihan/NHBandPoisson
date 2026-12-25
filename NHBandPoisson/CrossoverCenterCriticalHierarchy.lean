module

public import NHBandPoisson.CrossoverCenterCriticalLimit
public import NHBandPoisson.CrossoverCenterFiniteCoareaResponse
public import NHBandPoisson.CrossoverMovingOffsetConvergence

/-! Local-uniform convergence of the normalized finite divided Schur response. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "I[" k "]" => FlagLowerEntry (k+1)→ℂ
local notation "P[" k "]" => C(unitInterval,EuclideanSpace ℂ (F[k]×F[k]))
local notation "X[" k "]" => (C(unitInterval,F[k]→ℝ)×C(unitInterval,F[k]→F[k]→ℂ))

/-- The unmarked, normalized finite divided Schur response. -/
def crossoverCenterFiniteResponse (k l p : ℕ)
    (d : F[k] ⊕ Fin (((k+1)+p)*(l+1)-(k+1)) ≃ Site ((k+1)+p) (l+1))
    (ξ : F[k]→ℂ) : ℝ :=
  crossoverSpatialFiniteDividedHaarTest k l _ p d ξ 0 1

/-- A pivot ordering for the actual finite model exists at every width above the rank. -/
def crossoverCenterFiniteResponseOrdering (k l p : ℕ) :
    F[k] ⊕ Fin (((k+1)+p)*(l+1)-(k+1)) ≃ Site ((k+1)+p) (l+1) :=
  let W := (k+1)+p
  let N := W*(l+1)
  let m := N-(k+1)
  let n := N-1
  have hN : 0<N := Nat.mul_pos (Nat.succ_pos k |>.trans_le (Nat.le_add_right _ _)) (Nat.succ_pos l)
  have hSize : (l+1)*W=n+1 := by
    rw [Nat.mul_comm]
    change N=N-1+1
    omega
  have hRank : (k+1)+m=n+1 := by
    have h : k+1≤N := (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos l))
    unfold m n
    omega
  schurFlagRingLayout hSize hRank

set_option maxHeartbeats 9000000 in
theorem exists_crossoverCenterCriticalHierarchy
    (k : ℕ) (L p : ℕ→ℕ) (hL : Tendsto L atTop atTop) (hp : Tendsto p atTop atTop)
    {τ : ℝ} (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ ((1+L n+1:ℕ):ℝ)/(((k+1)+p n:ℕ):ℝ)) atTop (𝓝 τ)) :
    let T := τ/(2/3)
    let hT : 0<T := div_pos hτ (by norm_num)
    let η := (ENNReal.ofReal (Real.pi⁻¹))^Fintype.card (FlagLowerEntry (k+1)) • (volume : Measure I[k])
    let l n := 1+L n
    let d₀ n := crossoverCenterFiniteResponseOrdering k (l n) (p n)
    ∃ (B : ProbabilityMeasure P[k]) (F : ProbabilityMeasure X[k]),
      crossoverCompactBridgeHasSchedules (k+1) hT B ∧
      F=crossoverCholeskyEndpointBridge hT (fun _ ↦ 0) k (crossoverCholeskyEndpointZero k) ∧
      (∀ d : F[k]→ℂ, Integrable
        (fun z ↦ crossoverCenterContinuumWindingSource d z*crossoverCenterContinuumBorderAt τ d z)
        (((complexUnitaryHaar F[k]).prod η).prod ((B:Measure P[k]).prod (F:Measure X[k])))) ∧
      (∀ d : F[k]→ℂ, ((crossoverCenterCriticalPin k τ B F d).re:ℂ)=crossoverCenterCriticalPin k τ B F d) ∧
      TendstoLocallyUniformly
        (fun n ξ ↦ crossoverCenterFiniteResponse k (l n) (p n) (d₀ n) ξ)
        (fun ξ ↦ (crossoverCenterCriticalPin k τ B F ξ).re) atTop := by
  intro T hT η l d₀
  let W (n : ℕ) := (k+1)+p n
  have hW : ∀ n,0<W n := fun n ↦ Nat.succ_pos k |>.trans_le (Nat.le_add_right _ _)
  have hWidth : Tendsto W atTop atTop := tendsto_atTop_mono (fun _ ↦ Nat.le_add_left _ _) hp
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_add_left _ _) hL
  have hl₀ : ∀ᶠ n in atTop,3≤l n+1 := (hL.eventually_ge_atTop 1).mono fun n hn ↦ by unfold l; omega
  have hRatio' : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ) := by
    simpa only [l,W,Nat.cast_add,Nat.cast_one] using hRatio
  obtain ⟨B,F,hBridge,hFrame,hInt,hLim⟩ :=
    exists_tendsto_crossoverCenterNormalizedPin_critical k L W hL hW hWidth hτ hRatio
  have hMass := eventually_crossoverSpatialTrueTangentMass_ne_zero_ne_top k l W hτ hl hWidth hW hRatio'
  have hMoving (dN : ℕ→F[k]→ℂ) (d : F[k]→ℂ) (hdN : Tendsto dN atTop (𝓝 d)) :
      Tendsto (fun n ↦ (crossoverCenterFiniteResponse k (l n) (p n) (d₀ n) (dN n):ℂ))
        atTop (𝓝 (crossoverCenterCriticalPin k τ B F d)) := by
    let D := ‖diagonal d‖+1
    have hD : 0≤D := by unfold D; positivity
    have hDiag : Continuous (diagonal : (F[k]→ℂ)→Matrix F[k] F[k] ℂ) :=
      continuous_id.matrix_diagonal
    have hNorm : ∀ᶠ n in atTop,‖diagonal (dN n)‖≤D :=
      (hDiag.norm.continuousAt.tendsto.comp hdN).eventually_le_const (show ‖diagonal d‖<D from lt_add_one _)
    have hFinite := eventually_integrable_crossoverSpatialPinCoordinateWeight_uniform k hτ (K:=0)
      le_rfl hD l W hl hWidth hW hRatio'
    refine (hLim dN d hdN).congr' ?_
    filter_upwards [hFinite,hMass,hl₀,hNorm,hp.eventually_ge_atTop 1] with n hF hM hT hN hp₀
    have hp₁ : 0<p n := by omega
    have hFin := hF (dN n) 0 hN (fun i ↦ by simp)
    have hc := crossoverSpatialFiniteDividedHaarTest_one_eq_integral k (l n) _ (p n) hp₁
      (d₀ n) hT hM.1 hM.2 (dN n) 0 hFin
    change _=(crossoverCenterFiniteResponse k (l n) (p n) (d₀ n) (dN n):ℂ)
    unfold crossoverCenterNormalizedPin crossoverCenterFiniteResponse
    rw [show W n-(k+1)=p n from Nat.add_sub_cancel_left (k+1) (p n)]
    exact hc.symm
  refine ⟨B,F,hBridge,hFrame,hInt,?_,?_⟩
  · intro d
    have h := hMoving (fun _ ↦ d) d tendsto_const_nhds
    exact tendsto_nhds_unique (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Complex.continuous_re.continuousAt.tendsto.comp h) |>.congr (fun _ ↦ by simp)) h
  · apply tendstoLocallyUniformly_of_movingOffset
    intro d dN hdN
    simpa only [Function.comp_def,Complex.ofReal_re] using
      Complex.continuous_re.continuousAt.tendsto.comp (hMoving dN d hdN)

end NHBandPoisson
