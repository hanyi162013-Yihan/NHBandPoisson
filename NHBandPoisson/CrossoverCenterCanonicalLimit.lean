module

public import NHBandPoisson.CrossoverCenterCriticalHierarchy
public import Mathlib.Analysis.SpecificLimits.Basic

/-! The critical response with its canonical compact and positive cone bridge laws. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "I[" k "]" => FlagLowerEntry (k+1)→ℂ
local notation "P[" k "]" => C(unitInterval,EuclideanSpace ℂ (F[k]×F[k]))
local notation "X[" k "]" => (C(unitInterval,F[k]→ℝ)×C(unitInterval,F[k]→F[k]→ℂ))

def crossoverCenterCompactBridge (k : ℕ) {T : ℝ} (hT : 0<T) : ProbabilityMeasure P[k] :=
  (exists_crossoverCompactBridgePathLimit (k+1) (Nat.succ_pos k) hT).choose

theorem crossoverCenterCompactBridge_hasSchedules (k : ℕ) {T : ℝ} (hT : 0<T) :
    crossoverCompactBridgeHasSchedules (k+1) hT (crossoverCenterCompactBridge k hT) :=
  (exists_crossoverCompactBridgePathLimit (k+1) (Nat.succ_pos k) hT).choose_spec.1

def crossoverCenterCanonicalLimit (k : ℕ) {τ : ℝ} (hτ : 0<τ) (d : F[k]→ℂ) : ℂ :=
  let T := τ/(2/3)
  let hT : 0<T := div_pos hτ (by norm_num)
  crossoverCenterCriticalPin k τ (crossoverCenterCompactBridge k hT)
    (crossoverCholeskyEndpointBridge hT (fun _ ↦ 0) k (crossoverCholeskyEndpointZero k)) d

theorem crossoverCenterCanonicalLimit_convergence
    (k : ℕ) (L p : ℕ→ℕ) (hL : Tendsto L atTop atTop) (hp : Tendsto p atTop atTop)
    {τ : ℝ} (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ ((1+L n+1:ℕ):ℝ)/(((k+1)+p n:ℕ):ℝ)) atTop (𝓝 τ)) :
    let T := τ/(2/3)
    let hT : 0<T := div_pos hτ (by norm_num)
    let B := crossoverCenterCompactBridge k hT
    let F := crossoverCholeskyEndpointBridge hT (fun _ ↦ 0) k (crossoverCholeskyEndpointZero k)
    let η := (ENNReal.ofReal (Real.pi⁻¹))^Fintype.card (FlagLowerEntry (k+1)) • (volume : Measure I[k])
    (∀ d : F[k]→ℂ, Integrable
      (fun z ↦ crossoverCenterContinuumWindingSource d z*crossoverCenterContinuumBorderAt τ d z)
      (((complexUnitaryHaar F[k]).prod η).prod ((B:Measure P[k]).prod (F:Measure X[k])))) ∧
    (∀ d : F[k]→ℂ, ((crossoverCenterCanonicalLimit k hτ d).re:ℂ)=crossoverCenterCanonicalLimit k hτ d) ∧
    TendstoLocallyUniformly
      (fun n ξ ↦ crossoverCenterFiniteResponse k (1+L n) (p n)
        (crossoverCenterFiniteResponseOrdering k (1+L n) (p n)) ξ)
      (fun ξ ↦ (crossoverCenterCanonicalLimit k hτ ξ).re) atTop := by
  intro T hT B F η
  obtain ⟨B',F',hB',hF',hInt,hReal,hLim⟩ :=
    exists_crossoverCenterCriticalHierarchy k L p hL hp hτ hRatio
  have hB : B'=B := eq_of_crossoverCompactBridgeHasSchedules (k+1) hT hB'
    (crossoverCenterCompactBridge_hasSchedules k hT)
  change F'=F at hF'
  subst B'
  subst F'
  exact ⟨hInt,hReal,hLim⟩

theorem crossoverCenterCanonicalLimit_aspectSchedule
    (k : ℕ) {τ : ℝ} (hτ : 0<τ) :
    ∃ L : ℕ→ℕ,Tendsto L atTop atTop ∧
      Tendsto (fun n ↦ ((1+L n+1:ℕ):ℝ)/(((k+1)+n:ℕ):ℝ)) atTop (𝓝 τ) := by
  let W (n : ℕ) : ℝ := (k+1:ℝ)+n
  let L n := ⌊τ*W n⌋₊
  have hW : Tendsto W atTop atTop := tendsto_atTop_add_const_left atTop _ tendsto_natCast_atTop_atTop
  have hL : Tendsto L atTop atTop := tendsto_nat_floor_atTop.comp (hW.const_mul_atTop hτ)
  have hFloor := (tendsto_nat_floor_mul_div_atTop hτ.le).comp hW
  have hInv := tendsto_inv_atTop_zero.comp hW
  have h₂ : Tendsto (fun n ↦ (2:ℝ)/W n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,Function.comp_def,mul_zero] using hInv.const_mul 2
  refine ⟨L,hL,?_⟩
  rw [← add_zero τ]
  refine (hFloor.add h₂).congr fun n ↦ ?_
  change (L n:ℝ)/W n+2/W n=((1+L n+1:ℕ):ℝ)/(((k+1)+n:ℕ):ℝ)
  simp only [W,Nat.cast_add,Nat.cast_one,← add_div]
  ring

/-- Convergence for an arbitrary sequence of block counts and widths. The
finite response uses the canonical pivot ordering for all sufficiently large widths. -/
theorem tendstoLocallyUniformly_crossoverCenterFiniteResponse
    (k : ℕ) (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    {τ : ℝ} (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    let p n := W n-(k+1)
    TendstoLocallyUniformly
      (fun n ξ ↦ crossoverCenterFiniteResponse k (l n) (p n)
        (crossoverCenterFiniteResponseOrdering k (l n) (p n)) ξ)
      (fun ξ ↦ (crossoverCenterCanonicalLimit k hτ ξ).re) atTop := by
  intro p
  let L n := l n-1
  have hL : Tendsto L atTop atTop := tendsto_atTop.2 fun b ↦
    (hl.eventually_ge_atTop (b+1)).mono fun n hn ↦ by unfold L; omega
  have hp : Tendsto p atTop atTop := tendsto_atTop.2 fun b ↦
    (hW.eventually_ge_atTop (b+k+1)).mono fun n hn ↦ by unfold p; omega
  have hL' : ∀ᶠ n in atTop,1+L n=l n :=
    (hl.eventually_ge_atTop 1).mono fun n hn ↦ Nat.add_sub_of_le hn
  have hW' : ∀ᶠ n in atTop,(k+1)+p n=W n :=
    (hW.eventually_ge_atTop (k+1)).mono fun n hn ↦ Nat.add_sub_of_le hn
  have hRatio' : Tendsto (fun n ↦ ((1+L n+1:ℕ):ℝ)/(((k+1)+p n:ℕ):ℝ)) atTop (𝓝 τ) := by
    apply hRatio.congr'
    filter_upwards [hL',hW'] with n hn hw
    rw [hn,hw,Nat.cast_add,Nat.cast_one]
  obtain ⟨_,_,h⟩ := crossoverCenterCanonicalLimit_convergence k L p hL hp hτ hRatio'
  exact h.congr_inseparable (hL'.mono fun n hn ξ ↦ .of_eq (by rw [hn]))

end NHBandPoisson
