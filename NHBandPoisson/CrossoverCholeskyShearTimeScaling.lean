module

public import NHBandPoisson.CrossoverFreeCholeskyState
public import NHBandPoisson.CrossoverBrownianFreeScale
public import NHBandPoisson.ProbabilityMeasureMapFamily

/-! The weighted Brownian shear law depends continuously on time
and the preceding paths, including the degenerate time-zero law. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "U[" k "]" => Fin k×Fin 2
local notation "H[" k "]" => (U[k]→P)
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ U[k])
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "Z[" k "]" => (X[k]×P)

theorem crossoverBrownianShearMeshFiberLaw_timeScale (k m : ℕ) {T t : ℝ} (hT : 0≤T) (ht : 0≤t)
    (w : unitInterval→M[k]) :
    crossoverBrownianShearMeshFiberLaw k m (T*t) w=
      (crossoverBrownianShearMeshFiberLaw k m t w).map (fun f : V[k] ↦ Real.sqrt T • f) := by
  let Q := Measure.pi (fun _ : U[k] ↦ (crossoverBrownianFreeDriverLaw t:Measure P))
  let Q' := Measure.pi (fun _ : U[k] ↦ (crossoverBrownianFreeDriverLaw (T*t):Measure P))
  let a (i : Fin (m+1)) := crossoverGridEndpoint m i.castSucc
  let b (i : Fin (m+1)) := crossoverGridEndpoint m i.succ
  let W (i : Fin (m+1)) := gaussianComplexMatrixRealification (w (a i))ᴴ
  let L := crossoverMatrixMeshLinearMap a b W
  let F (f : P) := Real.sqrt T • f
  let G (f : H[k]) := Real.sqrt T • f
  let S (f : V[k]) := Real.sqrt T • f
  have hF : Measurable F := by unfold F; fun_prop
  have hG : Measurable G := by unfold G; fun_prop
  have hS : Measurable S := by unfold S; fun_prop
  have hD : (crossoverBrownianFreeDriverLaw (T*t):Measure P)=
      (crossoverBrownianFreeDriverLaw t:Measure P).map F := by
    rw [crossoverBrownianFreeDriverLaw_scale (mul_nonneg hT ht),Real.sqrt_mul hT,
      crossoverBrownianFreeDriverLaw_scale ht,ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map,Measure.map_map hF (by fun_prop)]
    congr 1
    funext f
    change (Real.sqrt T*Real.sqrt t) • f=Real.sqrt T • (Real.sqrt t • f)
    rw [smul_smul]
  have hQ : Q'=Q.map G := by
    change Q'=Q.map (fun f i ↦ F (f i))
    rw [show Q=Measure.pi (fun _ : U[k] ↦ (crossoverBrownianFreeDriverLaw t:Measure P)) from rfl,
      Measure.pi_map_pi (fun _ ↦ hF.aemeasurable)]
    unfold Q'
    simp only [hD]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [crossoverBrownianShearMeshFiberLaw,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_pi]
  change Q'.map L=(Q.map L).map S
  rw [hQ,Measure.map_map L.continuous.measurable hG,Measure.map_map hS L.continuous.measurable]
  congr 1
  funext f
  exact map_smul L _ f

theorem crossoverFreeCholeskyShearFiber_timeScale (k : ℕ) {T : ℝ} (hT : 0<T) (x : Z[k]) :
    crossoverFreeCholeskyShearFiber k hT x=
      (crossoverFreeCholeskyShearFiber k zero_lt_one x).map (fun f : V[k] ↦ Real.sqrt T • f) := by
  let w (t : unitInterval) := crossoverTriangularShearWeight k (x,t)
  let S (f : V[k]) := Real.sqrt T • f
  have hS : Continuous S := by unfold S; fun_prop
  have h₁ := tendsto_crossoverFreeCholeskyShearFiber k zero_lt_one x
  have h₂ := tendsto_crossoverFreeCholeskyShearFiber k hT x
  have h := ((ProbabilityMeasure.continuous_map hS).tendsto _).comp h₁
  apply tendsto_nhds_unique h₂
  refine h.congr fun m ↦ ?_
  change (crossoverBrownianShearMeshFiberLaw k m (1/2) w).map S=
    crossoverBrownianShearMeshFiberLaw k m (T/2) w
  rw [show T/2=T*(1/2) by ring,crossoverBrownianShearMeshFiberLaw_timeScale k m hT.le (by norm_num) w]

def crossoverFreeCholeskyShearTimeFamily (k : ℕ) (p : ℝ×Z[k]) : ProbabilityMeasure V[k] :=
  (crossoverFreeCholeskyShearFiber k zero_lt_one p.2).map (fun f : V[k] ↦ Real.sqrt p.1 • f)

theorem continuous_crossoverFreeCholeskyShearTimeFamily (k : ℕ) :
    Continuous (crossoverFreeCholeskyShearTimeFamily k) := by
  let F (p : ℝ×V[k]) := Real.sqrt p.1 • p.2
  have hF : Continuous F := (Real.continuous_sqrt.comp continuous_fst).smul continuous_snd
  have h := (continuous_probabilityMeasure_map_family hF).comp
    (continuous_fst.prodMk ((continuous_crossoverFreeCholeskyShearFiber k zero_lt_one).comp continuous_snd))
  exact h

theorem crossoverFreeCholeskyShearTimeFamily_zero (k : ℕ) (x : Z[k]) :
    crossoverFreeCholeskyShearTimeFamily k (0,x)=diracProba (0:V[k]) := by
  apply ProbabilityMeasure.toMeasure_injective
  unfold crossoverFreeCholeskyShearTimeFamily
  rw [ProbabilityMeasure.toMeasure_map]
  have h : (fun f : V[k] ↦ Real.sqrt (0:ℝ) • f)=(fun _ ↦ (0:V[k])) := by
    funext f
    rw [Real.sqrt_zero]
    exact zero_smul ℝ f
  rw [h,Measure.map_const,measure_univ,one_smul]
  rfl

end NHBandPoisson
