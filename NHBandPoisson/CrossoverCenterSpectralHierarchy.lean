module

public import NHBandPoisson.CrossoverCenterFactorialWindowLimit

/-! The spectral-center hierarchy in the continuous finite divided-density normalization. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "P[" k "]" => C(unitInterval,EuclideanSpace ℂ (F[k]×F[k]))
local notation "X[" k "]" => (C(unitInterval,F[k]→ℝ)×C(unitInterval,F[k]→F[k]→ℂ))

/-- The finite Gaussian flag divided density at microscopic offsets,
with the same convention at collisions as in the paper. -/
def crossoverCenterFiniteGaussianDividedDensity (k l p : ℕ) (d : F[k]→ℂ) : ℝ :=
  let W := (k+1)+p
  let e := crossoverCenterFiniteResponseOrdering k l p
  let q := schurFlagRingPivots e (Nat.le_add_right (k+1) p)
  let c := crossoverSpatialMicroscopicScale l W
  (schurFlagFiniteDividedDensity e q (c • d)).toReal

/-- The spectral-center critical hierarchy of Theorem 1.7. -/
theorem crossoverCenterSpectralHierarchy
    (k : ℕ) (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    {τ : ℝ} (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    let p n := W n-(k+1)
    let N n := W n*(l n+1)
    let T := τ/(2/3)
    let hT : 0<T := div_pos hτ (by norm_num)
    let B := crossoverCenterCompactBridge k hT
    let F := crossoverCholeskyEndpointBridge hT (fun _ ↦ 0) k (crossoverCholeskyEndpointZero k)
    let η := crossoverSpatialStrictMeasure k
    (TendstoLocallyUniformly
      (fun n d ↦ crossoverCenterFiniteGaussianDividedDensity k (l n) (p n) d /
        ginibreMicroscopicDividedScale (k+1) (N n))
      (fun d ↦ (crossoverCenterCanonicalLimit k hτ d).re) atTop) ∧
    (∀ d : F[k]→ℂ,Integrable
      (fun z ↦ crossoverCenterContinuumWindingSource d z*crossoverCenterContinuumBorderAt τ d z)
      (((complexUnitaryHaar F[k]).prod η).prod ((B:Measure P[k]).prod (F:Measure X[k])))) ∧
    (∀ d : F[k]→ℂ, (∀ a : ℂ,
      crossoverCenterCanonicalFactorialDensity k hτ (fun i ↦ d i+a)=crossoverCenterCanonicalFactorialDensity k hτ d) ∧
      (∀ a : Circle,
      crossoverCenterCanonicalFactorialDensity k hτ ((a:ℂ) • d)=crossoverCenterCanonicalFactorialDensity k hτ d)) := by
  intro p N T hT B F η
  obtain ⟨L,hL,hR⟩ := crossoverCenterCanonicalLimit_aspectSchedule k hτ
  obtain ⟨hInt,_,_⟩ := crossoverCenterCanonicalLimit_convergence k L id hL tendsto_id hτ hR
  refine ⟨?_,hInt,fun d ↦ ⟨crossoverCenterCanonicalFactorialDensity_translate k hτ d,
    crossoverCenterCanonicalFactorialDensity_rotate k hτ d⟩⟩
  have hWeq : ∀ᶠ n in atTop,(k+1)+p n=W n :=
    (hW.eventually_ge_atTop (k+1)).mono fun n hn ↦ Nat.add_sub_of_le hn
  have hLim := tendstoLocallyUniformly_crossoverCenterFiniteResponse k l W hl hW hτ hRatio
  apply hLim.congr_inseparable
  filter_upwards [hWeq] with n hn d
  apply Inseparable.of_eq
  let m := ((k+1)+p n)*(l n+1)-(k+1)
  let e := crossoverCenterFiniteResponseOrdering k (l n) (p n)
  have hCard : (k+1)+m=((k+1)+p n)*(l n+1) :=
    Nat.add_sub_of_le ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  have h := crossoverSpatialFiniteDividedHaarTest_one_eq_finiteFlagFormula k (l n) m (p n) e hCard d
  dsimp only at h
  have hDen : ginibreMicroscopicDividedScale (k+1) (N n) =
      ginibreMicroscopicDividedScale (k+1) (((k+1)+p n)*(l n+1)) :=
    congrArg (fun w ↦ ginibreMicroscopicDividedScale (k+1) (w*(l n+1))) hn.symm
  rw [hDen]
  exact h

end NHBandPoisson
