module

public import NHBandPoisson.CrossoverWeightedCholeskyRowKernel
public import NHBandPoisson.CrossoverQuadraticFramePinnedKernelLimit

/-! The cyclic quadratic frame limits are given by a canonical
recursion of Gaussian bridge kernels with their return-density factors. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ (Fin k×Fin 2))
local notation "R[" k "]" => Matrix (Fin k×Fin 2) (Fin k×Fin 2) ℝ
local notation "Z[" k "]" => (X[k]×P)

def crossoverWeightedCholeskyState {T : ℝ} (hT : 0<T) : (k : ℕ) → Measure X[k+1]
  | 0 => (crossoverCholeskyDiagonalBridgeLaw T:Measure P).map
      (fun f ↦ (crossoverRankOneLogVector f,crossoverRankOnePositivePath f))
  | k+1 => crossoverWeightedCholeskyRowKernel (k+1) (Nat.succ_pos k) hT ∘ₘ
      ((crossoverWeightedCholeskyState hT k).prod (crossoverCholeskyDiagonalBridgeLaw T:Measure P))

theorem crossoverCholeskyRowReturnWeight_eq_density (k : ℕ) {T : ℝ} (hT : 0<T) (x : Z[k]) :
    let A := (T/2) • crossoverBrownianShearIntegratedGram k
      (fun u ↦ crossoverTriangularShearWeight k (x,u))
    crossoverCholeskyRowReturnWeight k hT x=
      crossoverShearEndpointDensity A 0/crossoverShearEndpointDensity ((T/2) • (1:R[k])) 0 := by
  intro A
  have hB : ((T/2) • (1:R[k])).PosSemidef := Matrix.PosSemidef.one.smul (by positivity)
  have hw := (continuous_crossoverTriangularShearWeight k).comp
    (continuous_const.prodMk continuous_id : Continuous (fun u : unitInterval ↦ (x,u)))
  rw [crossoverShearEndpointDensity_zero_ratio hB,crossoverCholeskyRowReturnWeight,
    crossoverBrownianShearFiber_endpoint_gram k (half_pos hT) _ hw
      (tendsto_crossoverFreeCholeskyShearFiber k hT x)]
  rfl

set_option maxHeartbeats 18000000 in
theorem exists_limit_crossoverWeightedCholeskyState
    (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ→ℕ) (hL : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (hFin : ∀ j n,ginibreFrameQuadraticTangentMeasure j (l n) (q n) (W n) univ<⊤)
    {T : ℝ} (hT : 0<T) (hTime : 3*τ/(2*(1-q₀))=T) (k : ℕ) :
    ∃ A : FiniteMeasure X[k+1], A≠0 ∧ (A:Measure X[k+1])=crossoverWeightedCholeskyState hT k ∧
      Tendsto (fun n ↦ crossoverQuadraticFramePathMeasure k (l n) (q n) (W n) (hFin k n))
        atTop (𝓝 A) := by
  induction k with
  | zero =>
    let I := GinibreHermitianComponent 1
    let b (x : I→P) := (1/2:ℝ) • x (.inl 0)
    let G (x : P) := (crossoverRankOneLogVector x,crossoverRankOnePositivePath x)
    let B := crossoverCholeskyDiagonalBridgeLaw T
    let A := (B.map G).toFiniteMeasure
    have hb : (crossoverHermitianComponentBridgeLaw 1 T).map b=B := by
      apply ProbabilityMeasure.toMeasure_injective
      let ν : Measure P := crossoverBrownianBridgePathLaw T
      let S (x : P) := (1/2:ℝ) • x
      have hS : Measurable S := by unfold S; fun_prop
      let i : I := .inl 0
      change (Measure.pi (fun _ : I ↦ ν)).map (S ∘ Function.eval i)=ν.map S
      rw [← Measure.map_map hS (measurable_pi_apply i),
        (measurePreserving_eval (fun _ : I ↦ ν) i).map_eq]
    refine ⟨A,ProbabilityMeasure.toFiniteMeasure_nonzero _,rfl,?_⟩
    have h := tendsto_crossoverQuadraticRankOneStateLaw q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ.le hRatio
    change Tendsto (fun n ↦ crossoverQuadraticRankOneStateLaw (l n) (q n) (W n)) atTop
      (𝓝 (((crossoverHermitianComponentBridgeLaw 1 (3*τ/(2*(1-q₀)))).map b).map G)) at h
    rw [hTime,hb] at h
    exact ((ProbabilityMeasure.toFiniteMeasure_continuous.tendsto (B.map G)).comp h).congr fun n ↦
      (crossoverQuadraticFramePathMeasure_rankOne (l n) (q n) (W n) (hFin 0 n)).symm
  | succ k ih =>
    obtain ⟨A₀,hA₀,hEq₀,h₀⟩ := ih
    let j := k+1
    let B := crossoverCholeskyDiagonalBridgeLaw T
    let K := crossoverWeightedCholeskyRowKernel j (Nat.succ_pos k) hT
    let F₀ := crossoverFreeCholeskyShearFiber j hT
    let Q := A₀.normalize.prod B
    have hT' : 3*(τ/2)/(2*(1-q₀))=T/2 := by rw [← hTime]; ring
    have hStep := exists_limit_crossoverQuadraticFramePathMeasure_succ_with_pinned_density k q hq₀ hq₀'
      hδ hδ' hq hBulk hQL l hL W hW hτ hRatio hFin hA₀ h₀
    dsimp only at hStep
    rw [hT',hTime] at hStep
    obtain ⟨F,A,_,hMesh,hA,hLim,hInt⟩ := hStep
    have hF : F=F₀ := by
      funext x
      exact tendsto_nhds_unique (hMesh x) (tendsto_crossoverFreeCholeskyShearFiber j hT x)
    refine ⟨A,hA,?_,hLim⟩
    change (A:Measure X[j+1])=K ∘ₘ ((crossoverWeightedCholeskyState hT k).prod (B:Measure P))
    rw [← hEq₀]
    have hNorm : (A₀:Measure X[j])=(A₀.mass:ℝ≥0∞) • (A₀.normalize:Measure X[j]) := by
      exact congrArg (fun m : FiniteMeasure X[j] ↦ (m:Measure X[j])) A₀.self_eq_mass_smul_normalize
    have hProd : (A₀:Measure X[j]).prod (B:Measure P)=
        (A₀.mass:ℝ≥0∞) • (Q:Measure Z[j]) := by
      rw [hNorm,Measure.prod_smul_left,← ProbabilityMeasure.toMeasure_prod]
    rw [hProd]
    change (A:Measure X[j+1])=((A₀.mass:ℝ≥0∞) • (Q:Measure Z[j])).bind K
    rw [Measure.bind_smul _ _ K.measurable.aemeasurable]
    apply Measure.ext_of_lintegral
    intro φ hφ
    rw [lintegral_smul_measure,Measure.lintegral_bind K.measurable.aemeasurable hφ.aemeasurable]
    rw [hInt φ hφ,hF]
    congr 1
    apply lintegral_congr
    intro x
    have hExtend : Measurable (fun z : V[j] ↦ crossoverQuadraticStateExtend j (x,z)) :=
      (continuous_crossoverQuadraticStateExtend j).measurable.comp (measurable_const.prodMk measurable_id)
    rw [crossoverWeightedCholeskyRowKernel_apply,lintegral_smul_measure,
      crossoverPinnedCholeskyRowKernel_apply,lintegral_map hφ hExtend,
      crossoverCholeskyRowReturnWeight_eq_density,smul_eq_mul]

end NHBandPoisson
