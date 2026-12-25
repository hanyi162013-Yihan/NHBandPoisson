module

public import NHBandPoisson.CrossoverShearFiberLaws
public import NHBandPoisson.CrossoverMatrixShearTerminalProjection

/-! Right multiplication of a deterministic shear weight transports
both the Gaussian mesh law and its continuum limit. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "U[" k "]" => Fin k×Fin 2
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "R[" k "]" => Matrix U[k] U[k] ℝ
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ U[k])

def crossoverShearRightTransport {k : ℕ} (C : M[k]) (f : V[k]) : V[k] :=
  ⟨fun t ↦ WithLp.toLp 2 (gaussianComplexMatrixRealification Cᴴ *ᵥ (f t).ofLp),
    continuous_crossoverMatrixMulVec.comp (continuous_const.prodMk f.continuous)⟩

theorem continuous_crossoverShearRightTransport {k : ℕ} (C : M[k]) :
    Continuous (crossoverShearRightTransport C) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_crossoverMatrixMulVec.comp (continuous_const.prodMk continuous_eval)

private theorem crossoverMatrixMeshPath_ofLp_eq_sum {A B J : Type*} [Fintype A] [Fintype B] [Fintype J]
    (a b : J→unitInterval) (w : J→Matrix A B ℝ) (f : B→P) (t : unitInterval) :
    (crossoverMatrixMeshPath a b w f t).ofLp = ∑ d, w d *ᵥ
      (fun i ↦ f i (min t (b d))-f i (min t (a d))) := by
  funext i
  simp only [crossoverMatrixMeshPath,ContinuousMap.coe_mk,WithLp.ofLp_toLp,
    crossoverWeightedMeshPath_apply,smul_eq_mul,Finset.sum_apply,Matrix.mulVec,dotProduct]
  exact Finset.sum_comm

theorem crossoverBrownianShearMeshFiberLaw_rightTransport (k m : ℕ) (T : ℝ)
    (w : unitInterval→M[k]) (C : M[k]) :
    crossoverBrownianShearMeshFiberLaw k m T (fun u ↦ w u*C)=
      (crossoverBrownianShearMeshFiberLaw k m T w).map (crossoverShearRightTransport C) := by
  let Q := ProbabilityMeasure.pi (fun _ : U[k] ↦ crossoverBrownianFreeDriverLaw T)
  let a (i : Fin (m+1)) := crossoverGridEndpoint m i.castSucc
  let b (i : Fin (m+1)) := crossoverGridEndpoint m i.succ
  let B := gaussianComplexMatrixRealification Cᴴ
  let D (i : Fin (m+1)) := gaussianComplexMatrixRealification (w (a i))ᴴ
  let D' (i : Fin (m+1)) := gaussianComplexMatrixRealification (w (a i)*C)ᴴ
  let L := crossoverMatrixMeshLinearMap a b D
  let L' := crossoverMatrixMeshLinearMap a b D'
  have hD (i : Fin (m+1)) : D' i=B*D i := by
    unfold B D D'
    rw [Matrix.conjTranspose_mul,gaussianComplexMatrixRealification_mul]
  apply ProbabilityMeasure.toMeasure_injective
  change (Q.map L':Measure V[k])=(((Q.map L).map (crossoverShearRightTransport C)):Measure V[k])
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (continuous_crossoverShearRightTransport C).measurable L.continuous.measurable]
  congr 1
  funext f
  apply ContinuousMap.ext
  intro t
  apply WithLp.ofLp_injective 2
  change (crossoverMatrixMeshPath a b D' f t).ofLp=B *ᵥ (crossoverMatrixMeshPath a b D f t).ofLp
  rw [crossoverMatrixMeshPath_ofLp_eq_sum,crossoverMatrixMeshPath_ofLp_eq_sum,Matrix.mulVec_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hD,Matrix.mulVec_mulVec]

theorem crossoverBrownianShearFiber_rightTransport {k : ℕ} {T : ℝ} (w : unitInterval→M[k])
    (C : M[k]) {μ ν : ProbabilityMeasure V[k]}
    (hμ : Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m T w) atTop (𝓝 μ))
    (hν : Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m T (fun u ↦ w u*C)) atTop (𝓝 ν)) :
    ν=μ.map (crossoverShearRightTransport C) := by
  have h := ((ProbabilityMeasure.continuous_map (continuous_crossoverShearRightTransport C)).tendsto μ).comp hμ
  exact tendsto_nhds_unique hν (h.congr (fun m ↦ (crossoverBrownianShearMeshFiberLaw_rightTransport k m T w C).symm))

end NHBandPoisson
