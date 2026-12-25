module

public import NHBandPoisson.CrossoverConeSortedSpectrumGenerator

/-! The Gaussian Cholesky Euler step has the radial generator on
spectral tests admitting a bounded cubic Taylor remainder. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped Topology

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent k
local notation "E[" k "]" => EuclideanSpace ℝ K[k]
local notation "V[" k "]" => Fin k → ℝ

/-- Lift a sorted logarithmic spectral test to the Gaussian
increment coordinates at a diagonal starting point. -/
def crossoverConeSpectralEulerTest {k : ℕ} (f : V[k] → ℝ) (x : V[k]) (u : E[k]) : ℝ :=
  f (crossoverConeSortedLogSpectrum (crossoverConeDiagonalIncrementGram x (WithLp.ofLp u)))

private theorem deriv_euclidean_axis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : EuclideanSpace ℝ ι → ℝ) (hF : ContDiffAt ℝ 2 F 0) (i : ι) :
    let φ (t : ℝ) := F (PiLp.single 2 i t)
    let e := (PiLp.single 2 i 1 : EuclideanSpace ℝ ι)
    deriv φ 0 = fderiv ℝ F 0 e ∧
      deriv (deriv φ) 0 = fderiv ℝ (fderiv ℝ F) 0 e e := by
  intro φ e
  let L : ℝ →L[ℝ] EuclideanSpace ℝ ι := (ContinuousLinearMap.id ℝ ℝ).smulRight e
  have hL (t : ℝ) : L t = PiLp.single 2 i t := by
    ext j
    by_cases h : j = i <;> simp [L,e,h]
  have hL₁ : L 1 = e := hL 1
  have hL₀ : L 0 = 0 := L.map_zero
  have hD (t : ℝ) : HasDerivAt L e t := by
    rw [← hL₁]
    exact L.hasDerivAt
  have hφ : φ = F ∘ L := funext fun t ↦ by simp only [φ,Function.comp_apply,hL]
  have hD₀ := (hF.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hD 0) hL₀.symm
  have hNear : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ F (L t) := by
    have hFill : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ ι), DifferentiableAt ℝ F z :=
      (hF.eventually (by norm_num)).mono fun _ hz ↦ hz.differentiableAt (by norm_num)
    have ht : Tendsto L (𝓝 (0 : ℝ)) (𝓝 (0 : EuclideanSpace ℝ ι)) := by
      simpa only [hL₀] using L.continuous.continuousAt.tendsto (x := (0 : ℝ))
    exact ht.eventually hFill
  have hφ' : deriv φ =ᶠ[𝓝 (0 : ℝ)] fun t ↦ fderiv ℝ F (L t) e := by
    filter_upwards [hNear] with t ht
    rw [hφ]
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hD t)).deriv
  have hF' := ((hF.fderiv_right (m := 1) le_rfl).differentiableAt_one).hasFDerivAt
  have hGrad := hF'.comp_hasDerivAt_of_eq 0 (hD 0) hL₀.symm
  have hGrad₀ : HasDerivAt (fun t ↦ fderiv ℝ F (L t) e)
      (fderiv ℝ (fderiv ℝ F) 0 e e) 0 := by
    have h := (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp_hasDerivAt 0 hGrad
    exact h
  exact ⟨hφ ▸ hD₀.deriv, hφ'.deriv_eq.trans hGrad₀.deriv⟩

private theorem crossoverCholeskyEulerGenerator_congr_diag {k : ℕ} (a : E[k])
    {Q R : Matrix K[k] K[k] ℝ} (h : ∀ d, Q d d = R d d) :
    crossoverCholeskyEulerGenerator k a Q = crossoverCholeskyEulerGenerator k a R := by
  simp only [crossoverCholeskyEulerGenerator,h]

theorem tendsto_crossoverConeSpectralEulerTest_radial_generator {k : ℕ} (f : V[k] → ℝ)
    {x : V[k]} (hx : StrictMono x) (hf : ContDiffAt ℝ 2 f x)
    (hCont : Continuous (crossoverConeSpectralEulerTest f x))
    (hSmooth : ContDiffAt ℝ 2 (crossoverConeSpectralEulerTest f x) 0) :
    let F := crossoverConeSpectralEulerTest f x
    let e (d : K[k]) := (PiLp.single 2 d 1 : E[k])
    let a : E[k] := WithLp.toLp 2 (fun d ↦ fderiv ℝ F 0 (e d))
    let Q : Matrix K[k] K[k] ℝ := fun d z ↦ fderiv ℝ (fderiv ℝ F) 0 (e d) (e z)
    ∀ {C : ℝ}, 0 ≤ C →
      (∀ u, |F u - crossoverGaussianQuadraticJet (F 0) a Q u| ≤ C * ‖u‖ ^ 3) →
      let μ := multivariateGaussian (0 : E[k]) (1 : Matrix K[k] K[k] ℝ)
      Tendsto (fun ε : ℝ ↦ ((∫ u, F (crossoverGaussianEulerVector ε (crossoverCholeskyEulerDrift k) u) ∂μ) -
        F 0) / ε ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 2 : ℝ) * crossoverConeRadialLaplacian f x)) := by
  intro F e a Q C hC hRem μ
  let G (d : K[k]) (t : ℝ) := F (PiLp.single 2 d t)
  have hG (d : K[k]) :
      deriv (G d) 0 = a d ∧ deriv (deriv (G d)) 0 = Q d d :=
    deriv_euclidean_axis F hSmooth d
  have hOne :
      a = WithLp.toLp 2 (fun d ↦ deriv (G d) 0) := by
    ext d
    exact (hG d).1.symm
  have hTwo (d : K[k]) : Q d d = (Matrix.diagonal (fun z ↦ deriv (deriv (G z)) 0)) d d := by
    rw [Matrix.diagonal_apply_eq]
    exact (hG d).2.symm
  have h := tendsto_crossoverCholeskyEulerTest_generator k F hCont a Q hC hRem
  have hRadial := crossoverCholeskyEulerGenerator_sorted_log_spectral_axes f hx hf
  have hEq : crossoverCholeskyEulerGenerator k a Q = (1 / 2 : ℝ) * crossoverConeRadialLaplacian f x := by
    calc
      _ = crossoverCholeskyEulerGenerator k a (Matrix.diagonal (fun z ↦ deriv (deriv (G z)) 0)) :=
        crossoverCholeskyEulerGenerator_congr_diag a hTwo
      _ = _ := by rw [hOne]; exact hRadial
  rwa [hEq] at h

end NHBandPoisson
