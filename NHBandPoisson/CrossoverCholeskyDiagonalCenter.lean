module

public import NHBandPoisson.CrossoverBrownianMeanResidual
public import NHBandPoisson.CrossoverCholeskyIndependentDiagPaths

/-! The common scalar Brownian mode in the unpinned Cholesky log
diagonals is independent of all relative log diagonal paths. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "I[" k "]" => Fin (k+1)
local notation "E[" k "]" => (I[k]→P)

theorem indepFun_crossoverCholeskyDiagonal_product_center (k : ℕ) (T : ℝ) (v : ℕ→ℝ) :
    IndepFun (crossoverBrownianDriverSum k) (crossoverBrownianDriverResidual k)
      (Measure.pi fun i : I[k] ↦ (crossoverCholeskyDiagonalFreePathLaw T (v i.val):Measure P)) := by
  let ρ : Measure P := crossoverBrownianFreeDriverLaw T
  let μ := Measure.pi (fun _ : I[k] ↦ ρ)
  let S := crossoverBrownianDriverSum k
  let Z := crossoverBrownianDriverResidual k
  let b (i : I[k]) : P := (T*v i.val) • unitIntervalTime
  let F (i : I[k]) (x : P) := (1/2:ℝ) • x+b i
  let A (x : E[k]) : E[k] := (1/2:ℝ) • x+b
  let f (x : P) := (1/2:ℝ) • x+S b
  let g (x : E[k]) := (1/2:ℝ) • x+Z b
  have hF (i : I[k]) : Measurable (F i) := by unfold F; fun_prop
  have hA : Measurable A := by unfold A; fun_prop
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hS : Measurable S := S.continuous.measurable
  have hZ : Measurable Z := Z.continuous.measurable
  have hMap (i : I[k]) : ρ.map (F i)=(crossoverCholeskyDiagonalFreePathLaw T (v i.val):Measure P) := by
    simp only [crossoverCholeskyDiagonalFreePathLaw,ProbabilityMeasure.toMeasure_map]
    rfl
  let _ (i : I[k]) : IsProbabilityMeasure (ρ.map (F i)) := hMap i ▸ inferInstance
  have hPi : μ.map A=Measure.pi (fun i : I[k] ↦ (crossoverCholeskyDiagonalFreePathLaw T (v i.val):Measure P)) := by
    change (Measure.pi (fun _ : I[k] ↦ ρ)).map (fun x i ↦ F i (x i))=_
    rw [Measure.pi_map_pi (fun i ↦ (hF i).aemeasurable)]
    simp only [hMap]
  have hS' : S ∘ A=f ∘ S := by
    funext x
    simp [A,f,map_add,map_smul]
  have hZ' : Z ∘ A=g ∘ Z := by
    funext x
    simp [A,g,map_add,map_smul]
  have hInd : IndepFun (S ∘ A) (Z ∘ A) μ := by
    rw [hS',hZ']
    exact (indepFun_crossoverBrownianDriverSum_residual k T).comp hf hg
  rw [← hPi]
  apply (indepFun_iff_map_prod_eq_prod_map_map hS.aemeasurable hZ.aemeasurable).mpr
  rw [Measure.map_map (hS.prodMk hZ) hA,Measure.map_map hS hA,Measure.map_map hZ hA]
  exact hInd.map_prod_eq_prod_map_map (hS.comp hA).aemeasurable (hZ.comp hA).aemeasurable

theorem indepFun_crossoverFreeCholeskyState_logDiagonal_center {T : ℝ} (hT : 0<T)
    (k : ℕ) (v : ℕ→ℝ) :
    IndepFun (crossoverBrownianDriverSum k) (crossoverBrownianDriverResidual k)
      ((((crossoverFreeCholeskyState hT v k).map Prod.fst).map (crossoverCholeskyLogHistories (k+1))):Measure E[k]) := by
  rw [map_crossoverFreeCholeskyState_logHistories,ProbabilityMeasure.toMeasure_pi]
  exact indepFun_crossoverCholeskyDiagonal_product_center k T v

end NHBandPoisson
