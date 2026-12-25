module

public import NHBandPoisson.CrossoverBrownianShearConstruction
public import NHBandPoisson.CrossoverCholeskyDiagonalDriver
public import NHBandPoisson.CrossoverTriangularWeightPath
public import NHBandPoisson.CrossoverQuadraticStateExtend
public import NHBandPoisson.CrossoverRankOneQuadraticStateLimit

/-! The free triangular path law is constructed by appending an
independent diagonal driver and the matrix-weighted shear row.
The construction works for any fixed diagonal drift profile. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "R" => C(unitInterval,ℝ)
local notation "Z[" k "]" => X[k]×R
local notation "I[" k "]" => Fin k×Fin 2
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ I[k])
local notation "H[" k "]" => I[k]→R

def crossoverFreeCholeskyShearFiber (k : ℕ) {T : ℝ} (hT : 0<T) :
    Z[k]→ProbabilityMeasure V[k] :=
  (exists_crossoverBrownianShear_fiber_limit k (half_pos hT) (crossoverTriangularShearWeight k)
    (continuous_crossoverTriangularShearWeight k)).choose

theorem continuous_crossoverFreeCholeskyShearFiber (k : ℕ) {T : ℝ} (hT : 0<T) :
    Continuous (crossoverFreeCholeskyShearFiber k hT) :=
  (exists_crossoverBrownianShear_fiber_limit k (half_pos hT) (crossoverTriangularShearWeight k)
    (continuous_crossoverTriangularShearWeight k)).choose_spec.1

theorem tendsto_crossoverFreeCholeskyShearFiber (k : ℕ) {T : ℝ} (hT : 0<T) (x : Z[k]) :
    Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m (T/2)
      (fun u ↦ crossoverTriangularShearWeight k (x,u))) atTop
      (𝓝 (crossoverFreeCholeskyShearFiber k hT x)) :=
  (exists_crossoverBrownianShear_fiber_limit k (half_pos hT) (crossoverTriangularShearWeight k)
    (continuous_crossoverTriangularShearWeight k)).choose_spec.2 x

theorem exists_crossoverFreeCholeskyShearReadout (k : ℕ) {T : ℝ} (hT : 0<T)
    (μ : ProbabilityMeasure Z[k]) :
    let Q := ProbabilityMeasure.pi (fun _ : I[k] ↦ crossoverBrownianFreeDriverLaw (T/2))
    ∃ G : Z[k]×H[k]→Z[k]×V[k],Measurable G ∧
      ∀ᵐ x ∂(μ:Measure Z[k]),(Q.map (fun z ↦ G (x,z)))=
        (crossoverFreeCholeskyShearFiber k hT x).map (fun f ↦ (x,f)) :=
  exists_crossoverBrownianShear_joint_coupling k (half_pos hT) μ (crossoverTriangularShearWeight k)
    (continuous_crossoverTriangularShearWeight k) (crossoverFreeCholeskyShearFiber k hT)
    (tendsto_crossoverFreeCholeskyShearFiber k hT)

def crossoverFreeCholeskyRankStep (k : ℕ) {T : ℝ} (hT : 0<T)
    (v : ℝ) (μ : ProbabilityMeasure X[k]) : ProbabilityMeasure X[k+1] :=
  let ρ := μ.prod (crossoverCholeskyDiagonalFreePathLaw T v)
  let Q := ProbabilityMeasure.pi (fun _ : I[k] ↦ crossoverBrownianFreeDriverLaw (T/2))
  let G := (exists_crossoverFreeCholeskyShearReadout k hT ρ).choose
  ((ρ.prod Q).map G).map (crossoverQuadraticStateExtend k)

set_option maxHeartbeats 9800000 in
theorem lintegral_crossoverFreeCholeskyRankStep (k : ℕ) {T : ℝ} (hT : 0<T)
    (v : ℝ) (μ : ProbabilityMeasure X[k]) (φ : X[k+1]→ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ p,φ p ∂(crossoverFreeCholeskyRankStep k hT v μ:Measure X[k+1])) =
      ∫⁻ x,∫⁻ f,φ (crossoverQuadraticStateExtend k (x,f))
        ∂(crossoverFreeCholeskyShearFiber k hT x:Measure V[k])
        ∂((μ.prod (crossoverCholeskyDiagonalFreePathLaw T v)):Measure Z[k]) := by
  let ρ := μ.prod (crossoverCholeskyDiagonalFreePathLaw T v)
  let Q := ProbabilityMeasure.pi (fun _ : I[k] ↦ crossoverBrownianFreeDriverLaw (T/2))
  let G := (exists_crossoverFreeCholeskyShearReadout k hT ρ).choose
  obtain ⟨hG,hLaw⟩ := (exists_crossoverFreeCholeskyShearReadout k hT ρ).choose_spec
  let F := crossoverQuadraticStateExtend k
  have hF := (continuous_crossoverQuadraticStateExtend k).measurable
  have hRead : Measurable (fun p ↦ φ (F (G p))) := hφ.comp (hF.comp hG)
  change (∫⁻ p,φ p ∂((((ρ.prod Q).map G).map F):Measure X[k+1]))=_
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,
    Measure.map_map hF hG,lintegral_map hφ (hF.comp hG),
    lintegral_prod (fun p ↦ φ ((F ∘ G) p)) hRead.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hLaw] with x hx
  have hGx : Measurable (fun z : H[k] ↦ G (x,z)) := hG.comp (measurable_const.prodMk measurable_id)
  have hEmbed : Measurable (fun f : V[k] ↦ (x,f)) := measurable_const.prodMk measurable_id
  have hx' : ((Q:Measure H[k]).map (fun z ↦ G (x,z)))=
      (crossoverFreeCholeskyShearFiber k hT x:Measure V[k]).map (fun f ↦ (x,f)) := by
    simpa only [ProbabilityMeasure.toMeasure_map] using
      congrArg (fun p : ProbabilityMeasure (Z[k]×V[k]) ↦ (p:Measure (Z[k]×V[k]))) hx
  have h := lintegral_map (μ:=(Q:Measure H[k])) (hφ.comp hF) hGx
  rw [hx',lintegral_map (hφ.comp hF) hEmbed] at h
  exact h.symm

def crossoverFreeCholeskyState {T : ℝ} (hT : 0<T) (v : ℕ→ℝ) :
    (k : ℕ)→ProbabilityMeasure X[k+1]
  | 0 => (crossoverCholeskyDiagonalFreePathLaw T (v 0)).map
      (fun f ↦ (crossoverRankOneLogVector f,crossoverRankOnePositivePath f))
  | k+1 => crossoverFreeCholeskyRankStep (k+1) hT (v (k+1)) (crossoverFreeCholeskyState hT v k)

def crossoverFreeWeylCholeskyState {T : ℝ} (hT : 0<T) (k : ℕ) : ProbabilityMeasure X[k+1] :=
  crossoverFreeCholeskyState hT (fun i ↦ ((k:ℝ)-2*(i:ℝ))/4) k

end NHBandPoisson
