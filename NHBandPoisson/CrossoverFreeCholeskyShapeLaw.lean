module

public import NHBandPoisson.CrossoverFreeCholeskyHistoryLaw
public import NHBandPoisson.CrossoverFreeCholeskyHistoryReadout
public import NHBandPoisson.CrossoverCholeskyDiagonalCenter
public import NHBandPoisson.CrossoverCholeskyShape
public import NHBandPoisson.CrossoverFreeCholeskyLogDetPath

/-! The determinant-one part of the free Cholesky state is independent
of its Brownian log-determinant path. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "H[" k "]" => (Fin k→P)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)

def crossoverFreeCholeskyShapeKernel {T : ℝ} (hT : 0<T) (k : ℕ) : Kernel H[k+1] X[k+1] :=
  (crossoverFreeCholeskyHistoryKernel hT k).map (crossoverCholeskyDeterminantOneState (k+1))

theorem crossoverFreeCholeskyShapeKernel_apply {T : ℝ} (hT : 0<T) (k : ℕ) (p : H[k+1]) :
    crossoverFreeCholeskyShapeKernel hT k p=
      (crossoverFreeCholeskyHistoryKernel hT k p).map (crossoverCholeskyDeterminantOneState (k+1)) :=
  Kernel.map_apply _ (continuous_crossoverCholeskyDeterminantOneState _).measurable p

instance crossoverFreeCholeskyShapeKernel_isMarkovKernel {T : ℝ} (hT : 0<T) (k : ℕ) :
    IsMarkovKernel (crossoverFreeCholeskyShapeKernel hT k) where
  isProbabilityMeasure p := by
    rw [crossoverFreeCholeskyShapeKernel_apply]
    exact (Measure.isProbabilityMeasure_map_iff
      (continuous_crossoverCholeskyDeterminantOneState _).measurable.aemeasurable).mpr inferInstance

theorem crossoverFreeCholeskyShapeKernel_residual {T : ℝ} (hT : 0<T) (k : ℕ) (p : H[k+1]) :
    crossoverFreeCholeskyShapeKernel hT k (crossoverBrownianDriverResidual k p)=
      crossoverFreeCholeskyShapeKernel hT k p := by
  let s : P := -((((k+1:ℕ):ℝ)⁻¹) • crossoverBrownianDriverSum k p)
  have h : crossoverBrownianDriverResidual k p=(fun i ↦ s+p i) := by
    funext i
    change p i-(((k+1:ℕ):ℝ)⁻¹) • crossoverBrownianDriverSum k p=s+p i
    unfold s
    abel
  rw [h,crossoverFreeCholeskyShapeKernel_apply,crossoverFreeCholeskyShapeKernel_apply,
    crossoverFreeCholeskyHistoryKernel_commonScale,
    Measure.map_map (continuous_crossoverCholeskyDeterminantOneState _).measurable
      (continuous_crossoverCholeskyPathScale s).measurable]
  congr 1
  funext x
  exact crossoverCholeskyDeterminantOneState_commonScale (Nat.succ_pos k) s x

theorem crossoverCholeskyLogDetPath_eq_sum_histories (k : ℕ) (x : X[k+1]) :
    crossoverCholeskyLogDetPath (k+1) x=
      (2:ℝ) • crossoverBrownianDriverSum k (crossoverCholeskyStateHistories (k+1) x) := by
  apply ContinuousMap.ext
  intro t
  simp [crossoverCholeskyLogDetPath,crossoverCholeskyLogDetEval,crossoverBrownianDriverSum,
    crossoverCholeskyStateHistories,crossoverCholeskyLogHistories,sum_apply,smul_eq_mul]

theorem map_crossoverFreeCholeskyHistoryKernel_logDet_shape {T : ℝ} (hT : 0<T) (k : ℕ) (p : H[k+1]) :
    (crossoverFreeCholeskyHistoryKernel hT k p).map (fun x ↦
      (crossoverCholeskyLogDetPath (k+1) x,crossoverCholeskyDeterminantOneState (k+1) x))=
      (Measure.dirac ((2:ℝ) • crossoverBrownianDriverSum k p)).prod
        (crossoverFreeCholeskyShapeKernel hT k (crossoverBrownianDriverResidual k p)) := by
  let u : P := (2:ℝ) • crossoverBrownianDriverSum k p
  let A := crossoverCholeskyDeterminantOneState (k+1)
  let κ := crossoverFreeCholeskyHistoryKernel hT k
  have h : (fun x : X[k+1] ↦ (crossoverCholeskyLogDetPath (k+1) x,A x))=ᵐ[κ p]
      fun x ↦ (u,A x) := by
    filter_upwards [ae_crossoverFreeCholeskyHistoryKernel_histories hT k p] with x hx
    simp only [crossoverCholeskyLogDetPath_eq_sum_histories,hx,u]
  have hA := (continuous_crossoverCholeskyDeterminantOneState (k+1)).measurable
  have hEmbed : Measurable (Prod.mk u : X[k+1]→P×X[k+1]) := measurable_const.prodMk measurable_id
  rw [Measure.map_congr h,crossoverFreeCholeskyShapeKernel_residual,crossoverFreeCholeskyShapeKernel_apply,
    Measure.dirac_prod,Measure.map_map hEmbed hA]
  rfl

theorem map_crossoverFreeCholeskyState_logDet_shape {T : ℝ} (hT : 0<T) (v : ℕ→ℝ) (k : ℕ) :
    let π := Measure.pi (fun i : Fin (k+1) ↦ (crossoverCholeskyDiagonalFreePathLaw T (v i.val):Measure P))
    (crossoverFreeCholeskyState hT v k:Measure X[k+1]).map (fun x ↦
      (crossoverCholeskyLogDetPath (k+1) x,crossoverCholeskyDeterminantOneState (k+1) x))=
      (π.map (fun p ↦ (2:ℝ) • crossoverBrownianDriverSum k p)).prod
        ((crossoverFreeCholeskyShapeKernel hT k) ∘ₘ (π.map (crossoverBrownianDriverResidual k))) := by
  intro π
  let g (p : H[k+1]) := (2:ℝ) • crossoverBrownianDriverSum k p
  let Z := crossoverBrownianDriverResidual k
  let D := crossoverCholeskyDeterminantOneState (k+1)
  let L := crossoverCholeskyLogDetPath (k+1)
  let K := crossoverFreeCholeskyShapeKernel hT k
  let J (p : H[k+1]) := (g p,Z p)
  have hg : Measurable g := by unfold g; fun_prop
  have hZ : Measurable Z := Z.continuous.measurable
  have hJ : Measurable J := hg.prodMk hZ
  have hL : Measurable L := (continuous_crossoverCholeskyLogDetPath _).measurable
  have hD : Measurable D := (continuous_crossoverCholeskyDeterminantOneState _).measurable
  have hi : IndepFun g Z π := by
    have h := indepFun_crossoverCholeskyDiagonal_product_center k T v
    have hs : Measurable (fun s : P ↦ (2:ℝ) • s) := by fun_prop
    exact h.comp hs measurable_id
  rw [crossoverFreeCholeskyState_eq_historyKernel]
  change Measure.map (fun x ↦ (L x,D x)) (π.bind (crossoverFreeCholeskyHistoryKernel hT k))=_
  rw [Measure.map_bind (crossoverFreeCholeskyHistoryKernel hT k).measurable.aemeasurable (hL.prodMk hD).aemeasurable]
  change π.bind (fun p ↦ (crossoverFreeCholeskyHistoryKernel hT k p).map (fun x ↦
    (crossoverCholeskyLogDetPath (k+1) x,crossoverCholeskyDeterminantOneState (k+1) x)))=_
  simp_rw [map_crossoverFreeCholeskyHistoryKernel_logDet_shape]
  have hK : (fun p ↦ (Measure.dirac (g p)).prod (K (Z p)))=
      fun p ↦ (Kernel.id ∥ₖ K) (J p) := by
    funext p
    rw [Kernel.parallelComp_apply,Kernel.id_apply]
  change π.bind (fun p ↦ (Measure.dirac (g p)).prod (K (Z p)))=
    (π.map g).prod (K ∘ₘ (π.map Z))
  rw [hK,← Measure.bind_map hJ.aemeasurable (Kernel.measurable _).aemeasurable,
    show π.map J=(π.map g).prod (π.map Z) from hi.map_prod_eq_prod_map_map hg.aemeasurable hZ.aemeasurable]
  let : IsProbabilityMeasure (π.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  exact (Measure.prod_comp_right (μ := π.map g) (ν := π.map Z) (κ := K)).symm

theorem indepFun_crossoverFreeCholeskyState_logDet_shape {T : ℝ} (hT : 0<T) (v : ℕ→ℝ) (k : ℕ) :
    IndepFun (crossoverCholeskyLogDetPath (k+1)) (crossoverCholeskyDeterminantOneState (k+1))
      (crossoverFreeCholeskyState hT v k:Measure X[k+1]) := by
  let μ : Measure X[k+1] := crossoverFreeCholeskyState hT v k
  let L := crossoverCholeskyLogDetPath (k+1)
  let D := crossoverCholeskyDeterminantOneState (k+1)
  let π := Measure.pi (fun i : Fin (k+1) ↦ (crossoverCholeskyDiagonalFreePathLaw T (v i.val):Measure P))
  let g (p : H[k+1]) := (2:ℝ) • crossoverBrownianDriverSum k p
  let Z := crossoverBrownianDriverResidual k
  let μL := π.map g
  let μD := (crossoverFreeCholeskyShapeKernel hT k) ∘ₘ (π.map Z)
  have hg : Measurable g := by unfold g; fun_prop
  have hZ : Measurable Z := Z.continuous.measurable
  have hL : Measurable L := (continuous_crossoverCholeskyLogDetPath _).measurable
  have hD : Measurable D := (continuous_crossoverCholeskyDeterminantOneState _).measurable
  have hJ : Measurable (fun x ↦ (L x,D x)) := hL.prodMk hD
  let : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (crossoverFreeCholeskyState hT v k : Measure X[k+1]))
  let : IsProbabilityMeasure μL :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (π.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure μD := inferInstanceAs (IsProbabilityMeasure
    ((crossoverFreeCholeskyShapeKernel hT k) ∘ₘ (π.map Z)))
  have h : μ.map (fun x ↦ (L x,D x))=μL.prod μD :=
    map_crossoverFreeCholeskyState_logDet_shape hT v k
  have hfst : μ.map L=μL := by
    simpa only [Measure.map_map measurable_fst hJ,Function.comp_def,Measure.map_fst_prod,
      measure_univ,one_smul] using congrArg (Measure.map Prod.fst) h
  have hsnd : μ.map D=μD := by
    simpa only [Measure.map_map measurable_snd hJ,Function.comp_def,Measure.map_snd_prod,
      measure_univ,one_smul] using congrArg (Measure.map Prod.snd) h
  change IndepFun L D μ
  rw [indepFun_iff_map_prod_eq_prod_map_map hL.aemeasurable hD.aemeasurable,h,hfst,hsnd]

theorem map_crossoverFreeWeylCholeskyState_logDet_shape {T : ℝ} (hT : 0<T) (k : ℕ) :
    let μ := (crossoverFreeWeylCholeskyState hT k:Measure X[k+1])
    μ.map (fun x ↦ (crossoverCholeskyLogDetPath (k+1) x,crossoverCholeskyDeterminantOneState (k+1) x))=
      (crossoverBrownianFreeDriverLaw (((k+1:ℕ):ℝ)*T):Measure P).prod
        (μ.map (crossoverCholeskyDeterminantOneState (k+1))) := by
  intro μ
  have hi : IndepFun (crossoverCholeskyLogDetPath (k+1)) (crossoverCholeskyDeterminantOneState (k+1)) μ :=
    indepFun_crossoverFreeCholeskyState_logDet_shape hT _ k
  rw [hi.map_prod_eq_prod_map_map (continuous_crossoverCholeskyLogDetPath _).measurable.aemeasurable
    (continuous_crossoverCholeskyDeterminantOneState _).measurable.aemeasurable]
  rw [show μ.map (crossoverCholeskyLogDetPath (k+1))=_ from map_crossoverFreeWeylCholeskyState_logDetPath hT k]

end NHBandPoisson
