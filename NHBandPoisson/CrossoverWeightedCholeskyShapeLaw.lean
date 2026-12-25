module

public import NHBandPoisson.CrossoverWeightedCholeskyHistoryLaw
public import NHBandPoisson.CrossoverWeightedCholeskyHistoryReadout
public import NHBandPoisson.CrossoverCholeskyDiagonalBridgeCenter

/-! The finite cyclic quadratic limit splits into the scalar log
determinant bridge and a determinant-one weighted path measure. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory Topology

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "H[" k "]" => (Fin k→P)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)

def crossoverWeightedCholeskyShapeKernel {T : ℝ} (hT : 0<T) (k : ℕ) : Kernel H[k+1] X[k+1] :=
  (crossoverWeightedCholeskyHistoryKernel hT k).map (crossoverCholeskyDeterminantOneState (k+1))

theorem crossoverWeightedCholeskyShapeKernel_apply {T : ℝ} (hT : 0<T) (k : ℕ) (p : H[k+1]) :
    crossoverWeightedCholeskyShapeKernel hT k p=
      (crossoverWeightedCholeskyHistoryKernel hT k p).map (crossoverCholeskyDeterminantOneState (k+1)) :=
  Kernel.map_apply _ (continuous_crossoverCholeskyDeterminantOneState _).measurable p

instance crossoverWeightedCholeskyShapeKernel_isSFiniteKernel {T : ℝ} (hT : 0<T) (k : ℕ) :
    IsSFiniteKernel (crossoverWeightedCholeskyShapeKernel hT k) := by
  unfold crossoverWeightedCholeskyShapeKernel
  infer_instance

theorem crossoverWeightedCholeskyShapeKernel_residual {T : ℝ} (hT : 0<T) (k : ℕ) (p : H[k+1]) :
    crossoverWeightedCholeskyShapeKernel hT k (crossoverBrownianDriverResidual k p)=
      crossoverWeightedCholeskyShapeKernel hT k p := by
  let s : P := -((((k+1:ℕ):ℝ)⁻¹) • crossoverBrownianDriverSum k p)
  have h : crossoverBrownianDriverResidual k p=(fun i ↦ s+p i) := by
    funext i
    change p i-(((k+1:ℕ):ℝ)⁻¹) • crossoverBrownianDriverSum k p=s+p i
    unfold s
    abel
  rw [h,crossoverWeightedCholeskyShapeKernel_apply,crossoverWeightedCholeskyShapeKernel_apply,
    crossoverWeightedCholeskyHistoryKernel_commonScale,
    Measure.map_map (continuous_crossoverCholeskyDeterminantOneState _).measurable
      (continuous_crossoverCholeskyPathScale s).measurable]
  congr 1
  funext x
  exact crossoverCholeskyDeterminantOneState_commonScale (Nat.succ_pos k) s x

theorem map_crossoverWeightedCholeskyHistoryKernel_logDet_shape {T : ℝ} (hT : 0<T) (k : ℕ) (p : H[k+1]) :
    (crossoverWeightedCholeskyHistoryKernel hT k p).map (fun x ↦
      (crossoverCholeskyLogDetPath (k+1) x,crossoverCholeskyDeterminantOneState (k+1) x))=
      (Measure.dirac ((2:ℝ) • crossoverBrownianDriverSum k p)).prod
        (crossoverWeightedCholeskyShapeKernel hT k (crossoverBrownianDriverResidual k p)) := by
  let u : P := (2:ℝ) • crossoverBrownianDriverSum k p
  let A := crossoverCholeskyDeterminantOneState (k+1)
  let κ := crossoverWeightedCholeskyHistoryKernel hT k
  have h : (fun x : X[k+1] ↦ (crossoverCholeskyLogDetPath (k+1) x,A x))=ᵐ[κ p]
      fun x ↦ (u,A x) := by
    filter_upwards [ae_crossoverWeightedCholeskyHistoryKernel_histories hT k p] with x hx
    simp only [crossoverCholeskyLogDetPath_eq_sum_histories,hx,u]
  have hA := (continuous_crossoverCholeskyDeterminantOneState (k+1)).measurable
  have hEmbed : Measurable (Prod.mk u : X[k+1]→P×X[k+1]) := measurable_const.prodMk measurable_id
  rw [Measure.map_congr h,crossoverWeightedCholeskyShapeKernel_residual,crossoverWeightedCholeskyShapeKernel_apply,
    Measure.dirac_prod,Measure.map_map hEmbed hA]
  rfl

theorem map_crossoverWeightedCholeskyState_logDet_shape {T : ℝ} (hT : 0<T) (k : ℕ) :
    let π := Measure.pi (fun _ : Fin (k+1) ↦ (crossoverCholeskyDiagonalBridgeLaw T:Measure P))
    (crossoverWeightedCholeskyState hT k).map (fun x ↦
      (crossoverCholeskyLogDetPath (k+1) x,crossoverCholeskyDeterminantOneState (k+1) x))=
      (π.map (fun p ↦ (2:ℝ) • crossoverBrownianDriverSum k p)).prod
        ((crossoverWeightedCholeskyShapeKernel hT k) ∘ₘ (π.map (crossoverBrownianDriverResidual k))) := by
  intro π
  let g (p : H[k+1]) := (2:ℝ) • crossoverBrownianDriverSum k p
  let Z := crossoverBrownianDriverResidual k
  let D := crossoverCholeskyDeterminantOneState (k+1)
  let L := crossoverCholeskyLogDetPath (k+1)
  let K := crossoverWeightedCholeskyShapeKernel hT k
  let J (p : H[k+1]) := (g p,Z p)
  have hg : Measurable g := by unfold g; fun_prop
  have hZ : Measurable Z := Z.continuous.measurable
  have hJ : Measurable J := hg.prodMk hZ
  have hL : Measurable L := (continuous_crossoverCholeskyLogDetPath _).measurable
  have hD : Measurable D := (continuous_crossoverCholeskyDeterminantOneState _).measurable
  have hi : IndepFun g Z π := by
    have h := indepFun_crossoverCholeskyDiagonal_bridge_center k T
    have hs : Measurable (fun s : P ↦ (2:ℝ) • s) := by fun_prop
    exact h.comp hs measurable_id
  rw [crossoverWeightedCholeskyState_eq_historyKernel]
  change Measure.map (fun x ↦ (L x,D x)) (π.bind (crossoverWeightedCholeskyHistoryKernel hT k))=_
  rw [Measure.map_bind (crossoverWeightedCholeskyHistoryKernel hT k).measurable.aemeasurable (hL.prodMk hD).aemeasurable]
  change π.bind (fun p ↦ (crossoverWeightedCholeskyHistoryKernel hT k p).map (fun x ↦
    (crossoverCholeskyLogDetPath (k+1) x,crossoverCholeskyDeterminantOneState (k+1) x)))=_
  simp_rw [map_crossoverWeightedCholeskyHistoryKernel_logDet_shape]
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

theorem map_crossoverWeightedCholeskyState_logDet_shape_brownianBridge
    {T : ℝ} (hT : 0<T) (k : ℕ) :
    let π := Measure.pi (fun _ : Fin (k+1) ↦ (crossoverCholeskyDiagonalBridgeLaw T:Measure P))
    (crossoverWeightedCholeskyState hT k).map (fun x ↦
      (crossoverCholeskyLogDetPath (k+1) x,crossoverCholeskyDeterminantOneState (k+1) x))=
      (crossoverBrownianBridgePathLaw (((k+1:ℕ):ℝ)*T):Measure P).prod
        ((crossoverWeightedCholeskyShapeKernel hT k) ∘ₘ (π.map (crossoverBrownianDriverResidual k))) := by
  intro π
  rw [map_crossoverWeightedCholeskyState_logDet_shape,map_crossoverCholeskyDiagonalBridgeLaw_logDet hT k]

theorem map_crossoverWeightedCholeskyState_logDet_detOne {T : ℝ} (hT : 0<T) (k : ℕ) :
    let μ := crossoverWeightedCholeskyState hT k
    let D := crossoverCholeskyDeterminantOneState (k+1)
    μ.map (fun x ↦ (crossoverCholeskyLogDetPath (k+1) x,D x))=
      (crossoverBrownianBridgePathLaw (((k+1:ℕ):ℝ)*T):Measure P).prod (μ.map D) := by
  intro μ D
  let π := Measure.pi (fun _ : Fin (k+1) ↦ (crossoverCholeskyDiagonalBridgeLaw T:Measure P))
  let Z := crossoverBrownianDriverResidual k
  let ν := (crossoverWeightedCholeskyShapeKernel hT k) ∘ₘ (π.map Z)
  let ρ := (crossoverBrownianBridgePathLaw (((k+1:ℕ):ℝ)*T):Measure P)
  let L := crossoverCholeskyLogDetPath (k+1)
  have hJ : Measurable (fun x ↦ (L x,D x)) :=
    (continuous_crossoverCholeskyLogDetPath _).measurable.prodMk
      (continuous_crossoverCholeskyDeterminantOneState _).measurable
  have hZ : Measurable Z := Z.continuous.measurable
  let : IsProbabilityMeasure (π.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  let : SFinite ν := inferInstanceAs (SFinite ((crossoverWeightedCholeskyShapeKernel hT k) ∘ₘ (π.map Z)))
  let : IsProbabilityMeasure ρ := inferInstanceAs
    (IsProbabilityMeasure (crossoverBrownianBridgePathLaw (((k+1:ℕ):ℝ)*T):Measure P))
  have h : μ.map (fun x ↦ (L x,D x))=ρ.prod ν :=
    map_crossoverWeightedCholeskyState_logDet_shape_brownianBridge hT k
  have hD : μ.map D=ν := by
    simpa only [Measure.map_map measurable_snd hJ,Function.comp_def,Measure.map_snd_prod,
      measure_univ,one_smul] using congrArg (Measure.map Prod.snd) h
  rw [h,hD]

theorem exists_limit_crossoverWeightedCholesky_logDet_detOne
    (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ→ℕ) (hL : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (hFin : ∀ j n,ginibreFrameQuadraticTangentMeasure j (l n) (q n) (W n) Set.univ<⊤)
    {T : ℝ} (hT : 0<T) (hTime : 3*τ/(2*(1-q₀))=T) (k : ℕ) :
    ∃ A : FiniteMeasure X[k+1], A≠0 ∧
      Tendsto (fun n ↦ crossoverQuadraticFramePathMeasure k (l n) (q n) (W n) (hFin k n))
        atTop (𝓝 A) ∧
      (A:Measure X[k+1]).map (fun x ↦
        (crossoverCholeskyLogDetPath (k+1) x,crossoverCholeskyDeterminantOneState (k+1) x))=
        (crossoverBrownianBridgePathLaw (((k+1:ℕ):ℝ)*T):Measure P).prod
          ((A:Measure X[k+1]).map (crossoverCholeskyDeterminantOneState (k+1))) := by
  obtain ⟨A,hA,hEq,hLim⟩ := exists_limit_crossoverWeightedCholeskyState q hq₀ hq₀' hδ hδ' hq hBulk hQL
    l hL W hW hτ hRatio hFin hT hTime k
  refine ⟨A,hA,hLim,?_⟩
  rw [hEq]
  exact map_crossoverWeightedCholeskyState_logDet_detOne hT k

end NHBandPoisson
