module

public import NHBandPoisson.CrossoverShearCovarianceMoments
public import NHBandPoisson.WeakConvergenceVaryingReadout
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! The terminal projection of a finite-dimensional row is stable
under weak convergence and a uniform fourth moment bound. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix
open scoped Topology BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I
local notation "Pth" => C(unitInterval,E)
local notation "K" => Matrix I I ℝ
local notation "MP" => C(unitInterval,K)

def crossoverRowEndpointProduct (i j : I) (f : Pth) : C(unitInterval,ℝ) :=
  ⟨fun t ↦ (f t) i*(f 1) j, ((PiLp.continuous_apply 2 _ i).comp f.continuous).mul continuous_const⟩

theorem continuous_crossoverRowEndpointProduct (i j : I) :
    Continuous (crossoverRowEndpointProduct (I:=I) i j) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Pth×unitInterval ↦ (p.1 p.2) i*(p.1 1) j)
  have h₁ : Continuous (fun p : Pth×unitInterval ↦ (p.1 p.2) i) :=
    (PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) i).comp continuous_eval
  have h₂ : Continuous (fun p : Pth×unitInterval ↦ (p.1 1) j) :=
    (PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) j).comp
      ((continuous_eval_const (1:unitInterval)).comp continuous_fst)
  exact h₁.mul h₂

theorem norm_crossoverRowEndpointProduct_le (i j : I) (f : Pth) :
    ‖crossoverRowEndpointProduct i j f‖≤‖f‖^2 := by
  apply (ContinuousMap.norm_le (f:=crossoverRowEndpointProduct i j f) (sq_nonneg _)).mpr
  intro t
  have hCoord (s : unitInterval) (a : I) : ‖(f s) a‖≤‖f‖ :=
    (PiLp.norm_apply_le (f s) a).trans (f.norm_coe_le_norm s)
  change ‖(f t) i*(f 1) j‖≤‖f‖^2
  rw [norm_mul,pow_two]
  exact mul_le_mul (hCoord t i) (hCoord 1 j) (norm_nonneg _) (norm_nonneg _)

def crossoverMatrixPathOfEntries (f : I→I→C(unitInterval,ℝ)) : MP :=
  ⟨fun t i j ↦ f i j t, continuous_pi fun i ↦ continuous_pi fun j ↦ (f i j).continuous⟩

theorem continuous_crossoverMatrixPathOfEntries :
    Continuous (crossoverMatrixPathOfEntries (I:=I)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (I→I→C(unitInterval,ℝ))×unitInterval ↦ fun i j ↦ p.1 i j p.2)
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have h₁ : Continuous (fun p : (I→I→C(unitInterval,ℝ))×unitInterval ↦ p.1 i) :=
    (continuous_apply i).comp continuous_fst
  have h₂ : Continuous (fun p : (I→I→C(unitInterval,ℝ))×unitInterval ↦ p.1 i j) :=
    (continuous_apply j).comp h₁
  exact continuous_eval.comp (h₂.prodMk continuous_snd)

def crossoverMatrixRowEndpointCrossMoment (μ : ProbabilityMeasure Pth) : MP :=
  crossoverMatrixPathOfEntries fun i j ↦ ∫ f,crossoverRowEndpointProduct i j f ∂(μ:Measure Pth)

theorem tendsto_crossoverMatrixRowEndpointCrossMoment_of_fourth_bound
    {μ : ℕ→ProbabilityMeasure Pth} {ν : ProbabilityMeasure Pth} (hWeak : Tendsto μ atTop (𝓝 ν))
    (hν : Integrable (fun f : Pth ↦ ‖f‖^2) (ν:Measure Pth))
    (hμ : ∀ᶠ n in atTop,Integrable (fun f : Pth ↦ ‖f‖^2) (μ n:Measure Pth))
    {B : ℝ} (hFour : ∀ᶠ n in atTop,Integrable (fun f : Pth ↦ ‖f‖^4) (μ n:Measure Pth) ∧
      (∫ f : Pth,‖f‖^4 ∂(μ n:Measure Pth))≤B) :
    Tendsto (fun n ↦ crossoverMatrixRowEndpointCrossMoment (μ n)) atTop
      (𝓝 (crossoverMatrixRowEndpointCrossMoment ν)) := by
  apply continuous_crossoverMatrixPathOfEntries.continuousAt.tendsto.comp
  exact tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
    tendsto_crossover_integral_path_of_fourth_bound (crossoverRowEndpointProduct i j)
      (continuous_crossoverRowEndpointProduct i j) (norm_crossoverRowEndpointProduct_le i j)
      hWeak hν hμ hFour

def crossoverMatrixTerminalCoefficient (A : MP) : MP :=
  ⟨fun t ↦ A t*(A 1)⁻¹, A.continuous.matrix_mul continuous_const⟩

theorem continuousAt_crossoverMatrixTerminalCoefficient (A : MP) (hA : IsUnit (A 1).det) :
    ContinuousAt crossoverMatrixTerminalCoefficient A := by
  let C (p : MP×K) : MP := ⟨fun t ↦ p.1 t*p.2, p.1.continuous.matrix_mul continuous_const⟩
  have hC : Continuous C := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : (MP×K)×unitInterval ↦ p.1.1 p.2*p.1.2)
    exact (continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd)).matrix_mul continuous_fst.snd
  have hAt : ContinuousAt (fun f : MP ↦ f 1) A :=
    (continuous_eval_const (1:unitInterval)).continuousAt
  have hInv : ContinuousAt (fun f : MP ↦ (f 1)⁻¹) A :=
    (continuousAt_matrix_inv (A 1) (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hA.ne_zero)).comp (x:=A) hAt
  exact hC.continuousAt.comp (continuousAt_id.prodMk hInv)

theorem continuous_crossoverMatrixMulVec :
    Continuous (fun p : K×E ↦ (WithLp.toLp 2 (p.1 *ᵥ p.2.ofLp):E)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).comp
  apply continuous_pi
  intro i
  simp only [Matrix.mulVec,dotProduct]
  apply continuous_finsetSum
  intro j _
  have h₁ : Continuous (fun p : K×E ↦ p.1 i) := (continuous_apply i).comp continuous_fst
  have h₂ : Continuous (fun p : K×E ↦ p.1 i j) := (continuous_apply j).comp h₁
  exact h₂.mul ((PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) j).comp continuous_snd)

def crossoverMatrixTerminalRegressionPath (A : MP) (f : Pth) : Pth :=
  ⟨fun t ↦ f t-WithLp.toLp 2 (A t *ᵥ (f 1).ofLp),
    f.continuous.sub ((continuous_crossoverMatrixMulVec (I:=I)).comp (A.continuous.prodMk continuous_const))⟩

theorem continuous_crossoverMatrixTerminalRegressionPath :
    Continuous (fun p : MP×Pth ↦ crossoverMatrixTerminalRegressionPath p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (MP×Pth)×unitInterval ↦
    p.1.2 p.2-WithLp.toLp 2 (p.1.1 p.2 *ᵥ (p.1.2 1).ofLp))
  exact (continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd)).sub
    ((continuous_crossoverMatrixMulVec (I:=I)).comp
      ((continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd)).prodMk
        ((continuous_eval_const (1:unitInterval)).comp continuous_fst.snd)))

set_option maxHeartbeats 4900000 in
theorem tendsto_crossoverMatrixTerminalProjectedLaw_of_fourth_bound
    {μ : ℕ→ProbabilityMeasure Pth} {ν : ProbabilityMeasure Pth} (hWeak : Tendsto μ atTop (𝓝 ν))
    (hν : Integrable (fun f : Pth ↦ ‖f‖^2) (ν:Measure Pth))
    (hμ : ∀ᶠ n in atTop,Integrable (fun f : Pth ↦ ‖f‖^2) (μ n:Measure Pth))
    {B : ℝ} (hFour : ∀ᶠ n in atTop,Integrable (fun f : Pth ↦ ‖f‖^4) (μ n:Measure Pth) ∧
      (∫ f : Pth,‖f‖^4 ∂(μ n:Measure Pth))≤B)
    (hEndpoint : IsUnit ((crossoverMatrixRowEndpointCrossMoment ν) 1).det) :
    let A := fun n ↦ crossoverMatrixTerminalCoefficient (crossoverMatrixRowEndpointCrossMoment (μ n))
    let A₀ := crossoverMatrixTerminalCoefficient (crossoverMatrixRowEndpointCrossMoment ν)
    Tendsto (fun n ↦ (μ n).map (crossoverMatrixTerminalRegressionPath (A n))) atTop
      (𝓝 (ν.map (crossoverMatrixTerminalRegressionPath A₀))) := by
  intro A A₀
  have hK := tendsto_crossoverMatrixRowEndpointCrossMoment_of_fourth_bound hWeak hν hμ hFour
  have hA : Tendsto A atTop (𝓝 A₀) :=
    (continuousAt_crossoverMatrixTerminalCoefficient _ hEndpoint).tendsto.comp hK
  have hF (a : MP) : Continuous (crossoverMatrixTerminalRegressionPath a) :=
    continuous_crossoverMatrixTerminalRegressionPath.comp (continuous_const.prodMk continuous_id)
  apply tendsto_probabilityMeasure_map_of_varying_readout hWeak
    (fun n ↦ crossoverMatrixTerminalRegressionPath (A n)) (fun n ↦ (hF (A n)).measurable)
    (crossoverMatrixTerminalRegressionPath A₀) (hF A₀)
  intro ψ hψ f f₀ hf
  exact continuous_crossoverMatrixTerminalRegressionPath.continuousAt.tendsto.comp
    ((hA.comp hψ).prodMk_nhds hf)

end NHBandPoisson
