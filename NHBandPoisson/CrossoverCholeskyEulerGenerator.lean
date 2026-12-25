module

public import NHBandPoisson.CrossoverCholeskyEulerAxes
public import NHBandPoisson.CrossoverCholeskyCoordinateFlows
public import NHBandPoisson.CrossoverCholeskyRightShearVolume
public import NHBandPoisson.CrossoverCholeskyDiagonalDriver
public import NHBandPoisson.CrossoverGaussianEulerTaylorError

/-! In the orthonormal Cholesky coordinates the drift of the Gaussian
Euler step is half the logarithmic volume derivative of each flow.
The diagonal readout therefore has the Weyl drift and the two shear
readouts have zero drift. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Topology

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent k
local notation "E[" k "]" => EuclideanSpace ℝ K[k]
local notation "J[" k "]" => Matrix (FlagLowerEntry k×Fin 2) (Fin k) ℝ

def crossoverCholeskyFlowDivergence (k : ℕ) : K[k]→ℝ
  | .inl i => 2*(ginibreWeylFrequencyCenter k-(i.val:ℝ))
  | .inr _ => 0

def crossoverCholeskyShearAxisVolumeRatio {k : ℕ} (s : Fin k→ℝ) (C : J[k])
    (p : FlagLowerEntry k) (d : Fin 2) (t : ℝ) : ℝ :=
  let H := 1+Matrix.single p.2.val p.1 (crossoverCholeskyShearAxisEntry d t)
  (Matrix.fromBlocks 1 0 C (crossoverCholeskyRightStrictMatrix H)).det*
    crossoverCholeskyLogVolume s/crossoverCholeskyLogVolume s

def crossoverCholeskyAxisVolumeRatio {k : ℕ} (s : Fin k→ℝ) (C : J[k]) (t : ℝ) : K[k]→ℝ
  | .inl i =>
    let y := Pi.single i (t/2)
    (crossoverCholeskyRightDiagonalChart y).det*crossoverCholeskyLogVolume (s+y)/
      crossoverCholeskyLogVolume s
  | .inr (.inl p) => crossoverCholeskyShearAxisVolumeRatio s C p 0 t
  | .inr (.inr p) => crossoverCholeskyShearAxisVolumeRatio s C p 1 t

theorem hasDerivAt_log_crossoverCholeskyAxisVolumeRatio {k : ℕ}
    (s : Fin k→ℝ) (C : J[k]) (d : K[k]) (t : ℝ) :
    HasDerivAt (fun r ↦ Real.log (crossoverCholeskyAxisVolumeRatio s C r d))
      (crossoverCholeskyFlowDivergence k d) t := by
  have hS (p : FlagLowerEntry k) (q : Fin 2) (r : ℝ) :
      crossoverCholeskyShearAxisVolumeRatio s C p q r=1 :=
    crossoverCholeskyRightShear_volume_ratio p.2.val p.1 p.2.property (crossoverCholeskyShearAxisEntry q r) s C
  rcases d with d | (p | p)
  · exact hasDerivAt_log_crossoverCholeskyRightOrthonormalDiagonal_volume_ratio s d t
  · simpa only [crossoverCholeskyAxisVolumeRatio,hS,Real.log_one,crossoverCholeskyFlowDivergence] using
      (hasDerivAt_const t (0:ℝ))
  · simpa only [crossoverCholeskyAxisVolumeRatio,hS,Real.log_one,crossoverCholeskyFlowDivergence] using
      (hasDerivAt_const t (0:ℝ))

def crossoverCholeskyEulerDrift (k : ℕ) : E[k] :=
  WithLp.toLp 2 (fun d ↦ crossoverCholeskyFlowDivergence k d/2)

theorem crossoverCholeskyEulerDrift_diagonal {k : ℕ} (i : Fin k) :
    (crossoverCholeskyEulerDrift k (Sum.inl i))/2=crossoverCholeskyDiagonalWeylDrift k i := by
  change (2*(ginibreWeylFrequencyCenter k-(i.val:ℝ))/2)/2=_
  unfold crossoverCholeskyDiagonalWeylDrift
  ring

theorem crossoverCholeskyEulerDrift_shear {k : ℕ} (p : FlagLowerEntry k) (q : Fin 2) :
    crossoverCholeskyEulerDrift k (crossoverCholeskyShearAxisLabel p q)=0 := by
  fin_cases q <;> change (0:ℝ)/2=0 <;> norm_num

def crossoverCholeskyEulerGenerator (k : ℕ) (a : E[k]) (Q : Matrix K[k] K[k] ℝ) : ℝ :=
  (1/2:ℝ)*(∑ d, (Q d d + crossoverCholeskyFlowDivergence k d * a d))

set_option maxHeartbeats 4200000 in
theorem tendsto_crossoverCholeskyEulerTest_generator (k : ℕ)
    (f : E[k]→ℝ) (hf : Continuous f) (a : E[k]) (Q : Matrix K[k] K[k] ℝ)
    {C : ℝ} (hC : 0≤C)
    (hRem : ∀ x,|f x-crossoverGaussianQuadraticJet (f 0) a Q x|≤C*‖x‖^3) :
    let μ := multivariateGaussian (0:E[k]) (1:Matrix K[k] K[k] ℝ)
    Tendsto (fun ε : ℝ ↦ ((∫ x,f (crossoverGaussianEulerVector ε (crossoverCholeskyEulerDrift k) x) ∂μ)-
      f 0)/ε^2) (𝓝[>] (0:ℝ)) (𝓝 (crossoverCholeskyEulerGenerator k a Q)) := by
  intro μ
  have h := tendsto_crossoverGaussianEulerTest_generator f hf (f 0) a
    (crossoverCholeskyEulerDrift k) Q hC hRem
  change Tendsto _ _ (𝓝 ((∑ d,a d*(crossoverCholeskyFlowDivergence k d/2))+(1/2:ℝ)*Q.trace)) at h
  convert h using 1
  congr 1
  unfold crossoverCholeskyEulerGenerator Matrix.trace Matrix.diag
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  ring

end NHBandPoisson
