module

public import NHBandPoisson.CrossoverFreeCholeskyTimeFamily
public import NHBandPoisson.CrossoverBrownianShearEndpointDensity

/-! At small times the normalized terminal shear law of the
free Cholesky recursion tends to its Euclidean Gaussian tangent. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "E[" k "]" => EuclideanSpace ℝ (Fin k×Fin 2)
local notation "R[" k "]" => Matrix (Fin k×Fin 2) (Fin k×Fin 2) ℝ
local notation "V[" k "]" => C(unitInterval,E[k])
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "Z[" k "]" => (X[k]×P)

theorem crossoverCholeskyDiagonalTimeFamily_zero_weight (k : ℕ) (t : unitInterval) :
    crossoverTriangularShearWeight k ((crossoverCholeskyIdentityPath k,(0:P)),t)=1 := by
  have hA : crossoverPositiveShearPathWeight k (crossoverCholeskyIdentityPath k,t)=(1:M[k]) := by
    ext i j
    change (if i<j then 0 else if i=j then (Real.exp 0:ℂ) else (1:M[k]) i j)=(1:M[k]) i j
    by_cases h : i=j
    · subst j
      simp
    · simp [h]
  unfold crossoverTriangularShearWeight
  rw [hA]
  change (Real.exp 0:ℂ) • ((1:M[k])⁻¹)=1
  simp

theorem crossoverBrownianShearIntegratedGram_identity (k : ℕ) :
    crossoverBrownianShearIntegratedGram k (fun _ ↦ (1:M[k]))=1 := by
  ext i j
  change (∫ x : ℝ in (0:ℝ)..1,gaussianComplexMatrixRealification ((1:M[k])ᴴ*1) i j)=(1:R[k]) i j
  simp [gaussianComplexMatrixRealification_one]

def crossoverFreeCholeskyTangentShearLaw (v : ℕ→ℝ) (k : ℕ) (t : ℝ) : ProbabilityMeasure V[k+1] :=
  probabilityMeasureComposeKernel
    (probabilityMeasureKernelOfContinuous (crossoverFreeCholeskyShearFiber (k+1) zero_lt_one)
      (continuous_crossoverFreeCholeskyShearFiber (k+1) zero_lt_one))
    ((crossoverFreeCholeskyTimeFamily v k t).prod (crossoverCholeskyDiagonalTimeFamily (v (k+1)) t))

theorem continuous_crossoverFreeCholeskyTangentShearLaw (v : ℕ→ℝ) (k : ℕ) :
    Continuous (crossoverFreeCholeskyTangentShearLaw v k) :=
  (continuous_probabilityMeasureComposeKernel_of_continuous _
    (continuous_crossoverFreeCholeskyShearFiber (k+1) zero_lt_one)).comp
    (ProbabilityMeasure.continuous_prod.comp ((continuous_crossoverFreeCholeskyTimeFamily v k).prodMk
      (continuous_crossoverCholeskyDiagonalTimeFamily (v (k+1)))))

theorem crossoverFreeCholeskyTangentShearLaw_zero (v : ℕ→ℝ) (k : ℕ) :
    crossoverFreeCholeskyTangentShearLaw v k 0=
      crossoverFreeCholeskyShearFiber (k+1) zero_lt_one (crossoverCholeskyIdentityPath (k+1),0) := by
  let K := probabilityMeasureKernelOfContinuous (crossoverFreeCholeskyShearFiber (k+1) zero_lt_one)
    (continuous_crossoverFreeCholeskyShearFiber (k+1) zero_lt_one)
  apply ProbabilityMeasure.toMeasure_injective
  unfold crossoverFreeCholeskyTangentShearLaw
  rw [crossoverFreeCholeskyTimeFamily_zero,crossoverCholeskyDiagonalTimeFamily_zero]
  change ((diracProba (crossoverCholeskyIdentityPath (k+1))).prod (diracProba (0:P)):Measure Z[k+1]).bind K=_
  rw [ProbabilityMeasure.toMeasure_prod]
  change ((Measure.dirac (crossoverCholeskyIdentityPath (k+1))).prod (Measure.dirac (0:P))).bind K=_
  rw [Measure.dirac_prod_dirac,Measure.dirac_bind K.measurable]
  rfl

theorem map_crossoverFreeCholeskyTangentShearLaw_zero (v : ℕ→ℝ) (k : ℕ) :
    (crossoverFreeCholeskyTangentShearLaw v k 0).map (fun f : V[k+1] ↦ f 1)=
      zeroMeanMultivariateGaussianLaw ((1/2:ℝ) • (1:R[k+1])) := by
  let x : Z[k+1] := (crossoverCholeskyIdentityPath (k+1),0)
  have hMesh := tendsto_crossoverFreeCholeskyShearFiber (k+1) zero_lt_one x
  simp only [x,crossoverCholeskyDiagonalTimeFamily_zero_weight] at hMesh
  rw [crossoverFreeCholeskyTangentShearLaw_zero]
  have h := map_crossoverBrownianShearFiber_endpoint (k+1) (by norm_num : (0:ℝ)<1/2)
    (fun _ ↦ (1:M[k+1])) continuous_const hMesh
  rw [crossoverBrownianShearIntegratedGram_identity] at h
  exact h

theorem tendsto_crossoverFreeCholeskyTangentShearLaw_endpoint (v : ℕ→ℝ) (k : ℕ) :
    Tendsto (fun t ↦ (crossoverFreeCholeskyTangentShearLaw v k t).map (fun f : V[k+1] ↦ f 1))
      (𝓝[>] (0:ℝ)) (𝓝 (zeroMeanMultivariateGaussianLaw ((1/2:ℝ) • (1:R[k+1])))) := by
  rw [← map_crossoverFreeCholeskyTangentShearLaw_zero v k]
  exact ((ProbabilityMeasure.continuous_map (continuous_eval_const (1:unitInterval))).comp
    (continuous_crossoverFreeCholeskyTangentShearLaw v k)).continuousAt.continuousWithinAt

theorem crossoverFreeCholeskyTangentShearLaw_eq_rescaled {t : ℝ} (ht : 0<t) (v : ℕ→ℝ) (k : ℕ) :
    crossoverFreeCholeskyTangentShearLaw v k t=
      (probabilityMeasureComposeKernel (crossoverFreeCholeskyShearKernel (k+1) ht)
        ((crossoverFreeCholeskyState ht v k).prod (crossoverCholeskyDiagonalFreePathLaw t (v (k+1))))).map
        (fun f : V[k+1] ↦ (Real.sqrt t)⁻¹ • f) := by
  let j := k+1
  let S (f : V[j]) := (Real.sqrt t)⁻¹ • f
  let B (f : V[j]) := Real.sqrt t • f
  let K := crossoverFreeCholeskyShearKernel j ht
  let F := crossoverFreeCholeskyShearFiber j zero_lt_one
  let K₁ := probabilityMeasureKernelOfContinuous F (continuous_crossoverFreeCholeskyShearFiber j zero_lt_one)
  let μ := (((crossoverFreeCholeskyState ht v k).prod
    (crossoverCholeskyDiagonalFreePathLaw t (v j))):Measure Z[j])
  have hS : Measurable S := by unfold S; fun_prop
  have hB : Measurable B := by unfold B; fun_prop
  have hK : K.map S=K₁ := by
    ext x s hs
    rw [Kernel.map_apply _ hS]
    change Measure.map S (crossoverFreeCholeskyShearFiber j ht x:Measure V[j]) s=(F x:Measure V[j]) s
    rw [crossoverFreeCholeskyShearFiber_timeScale j ht x,ProbabilityMeasure.toMeasure_map]
    change (((F x:Measure V[j]).map B).map S) s=(F x:Measure V[j]) s
    rw [Measure.map_map hS hB]
    have hId : S ∘ B=id := by
      funext f
      change (Real.sqrt t)⁻¹ • (Real.sqrt t • f)=f
      rw [smul_smul,inv_mul_cancel₀ (Real.sqrt_pos.mpr ht).ne',one_smul]
    rw [hId,Measure.map_id]
  apply ProbabilityMeasure.toMeasure_injective
  unfold crossoverFreeCholeskyTangentShearLaw
  rw [crossoverFreeCholeskyTimeFamily_eq ht,crossoverCholeskyDiagonalTimeFamily_eq ht.le,
    ProbabilityMeasure.toMeasure_map]
  change K₁ ∘ₘ μ=(K ∘ₘ μ).map S
  rw [Measure.map_comp μ K hS,hK]

end NHBandPoisson
