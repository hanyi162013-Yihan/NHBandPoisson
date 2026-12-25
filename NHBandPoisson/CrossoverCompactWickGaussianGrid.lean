module

public import NHBandPoisson.CrossoverRetainedWickGaussianBlockGrid
public import NHBandPoisson.CrossoverGaussianUnitaryGridDisplacement

/-! Characteristic factorization for the full cyclic score against
every continuous observation of a fixed finite Gaussian unitary grid. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k r : ℕ}
local notation "I" => Fin k×Fin k
local notation "G" => ComplexUnitary (Fin k)
local notation "M" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 18000000 in
theorem tendsto_integral_crossoverCompactWickGaussianGrid_sub_zero [Nonempty (Fin k)]
    (H : I→M)
    {δ q₀ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ)
    (v : Fin (r+1)→unitInterval) (hv : Monotone v) (hv₀ : v 0=0) (hv₁ : v (Fin.last r)=1)
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop) (t : ℕ→ℝ) (ht : ∀ n,0<t n)
    (ht₀ : Tendsto t atTop (𝓝 0)) (T : ℝ) (hT : ∀ᶠ n in atTop,(L n:ℝ)*t n≤T)
    (ξ : ℝ) (g : C(Fin (r+1)→G,ℂ)) :
    let ν n := Measure.pi (fun _ : Fin (L n)×I ↦ gaussianReal 0 1)
    let W n := crossoverCompactWickScore H (crossoverScalarARWeight (q n) (L n)) (L n)
    let U n := crossoverGaussianUnitaryBlockGrid (L:=L n) 1 v (t n)
    let s n (x : Fin (L n)×I→ℝ) := Complex.exp (Complex.I*(↑(ξ*W n x):ℂ))
    Tendsto (fun n ↦ (∫ x,s n x*g (U n x) ∂ν n)-(∫ x,s n x ∂ν n)*(∫ x,g (U n x) ∂ν n))
      atTop (𝓝 0) := by
  intro ν W U s
  have hU (n : ℕ) : Measurable (U n) := measurable_crossoverGaussianUnitaryBlockGrid _ _ _
  refine tendsto_integral_crossoverCompactWickReadout_sub_zero H hδ hδ' h₀ h₀'
    q hq hBulk L hL U hU ξ g ?_
  intro m ν' B c W' z
  let d := (m+1)^2+m
  have hd : 0<d := by unfold d; positivity
  let V n := crossoverGaussianUnitaryBlockGrid (L:=L n) (k:=k) d v (t n)
  have hV (n : ℕ) : Measurable (V n) := measurable_crossoverGaussianUnitaryBlockGrid _ _ _
  have hz (n : ℕ) : Measurable (z n) := by
    have hW : Measurable (W' n) := measurable_crossoverNormalizedChannelWickSumOn _ _ _ _ _
    exact Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (hW.const_mul ξ)))
  have hz₁ (n : ℕ) (x : Fin (L n)×I→ℝ) : ‖z n x‖≤1 := (Complex.norm_exp_I_mul_ofReal _).le
  let A n := compactCharacteristicCovarianceCLM (ν n) (hU n) (hz n) (hz₁ n) g
  let Z n := compactCharacteristicCovarianceCLM (ν n) (hV n) (hz n) (hz₁ n) g
  have hGrid := tendsto_integral_norm_crossoverGaussianUnitaryGridTests_sub_zero hd v L t ht ht₀ g
  have hSub : Tendsto (fun n ↦ A n-Z n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hBound : Tendsto (fun n ↦ 2*(∫ x,‖g (U n x)-g (V n x)‖ ∂ν n)) atTop (𝓝 0) :=
      by simpa only [mul_zero] using hGrid.const_mul 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBound
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun n ↦ norm_compactCharacteristicCovarianceCLM_sub_le_integral
        (ν n) (hU n) (hV n) (hz n) (hz₁ n) g)
  have hZ : Tendsto Z atTop (𝓝 0) :=
    tendsto_integral_crossoverRetainedWickGaussianBlockGrid_sub_zero
      hd B crossoverCompactWickLag crossoverCompactWickLabel c
      (fun _ hu j ↦ crossoverCompactWickLag_le hu j) v hv hv₀ hv₁ L hL t ht ht₀ T hT ξ g
  change Tendsto A atTop (𝓝 0)
  simpa only [sub_add_cancel,zero_add] using hSub.add hZ

theorem tendsto_integral_crossoverCompactWickScaledGrid_sub_zero [Nonempty (Fin k)]
    (H : I→M)
    {δ q₀ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ)
    (v : Fin (r+1)→unitInterval) (hv : Monotone v) (hv₀ : v 0=0) (hv₁ : v (Fin.last r)=1)
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop) (t : ℕ→ℝ) (ht : ∀ n,0<t n)
    (ht₀ : Tendsto t atTop (𝓝 0)) (T : ℝ) (hT : ∀ᶠ n in atTop,(L n:ℝ)*t n≤T)
    (ξ : ℕ→ℝ) {ξ₀ : ℝ} (hξ : Tendsto ξ atTop (𝓝 ξ₀)) (g : C(Fin (r+1)→G,ℂ)) :
    let ν n := Measure.pi (fun _ : Fin (L n)×I ↦ gaussianReal 0 1)
    let W n := crossoverCompactWickScore H (crossoverScalarARWeight (q n) (L n)) (L n)
    let U n := crossoverGaussianUnitaryBlockGrid (L:=L n) 1 v (t n)
    let s n (x : Fin (L n)×I→ℝ) := Complex.exp (Complex.I*(↑(ξ n*W n x):ℂ))
    Tendsto (fun n ↦ (∫ x,s n x*g (U n x) ∂ν n)-(∫ x,s n x ∂ν n)*(∫ x,g (U n x) ∂ν n))
      atTop (𝓝 0) := by
  intro ν W U s
  exact tendsto_integral_crossoverCompactWickScaledReadout_sub_zero H hδ hδ' q hBulk L hL U
    (fun _ ↦ measurable_crossoverGaussianUnitaryBlockGrid _ _ _) ξ hξ g
    (tendsto_integral_crossoverCompactWickGaussianGrid_sub_zero H hδ hδ' h₀ h₀'
      q hq hBulk v hv hv₀ hv₁ L hL t ht ht₀ T hT ξ₀ g)

end NHBandPoisson
