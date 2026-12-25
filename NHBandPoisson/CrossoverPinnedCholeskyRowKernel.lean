module

public import NHBandPoisson.CrossoverFreeCholeskyRowKernel
public import NHBandPoisson.CrossoverPathTerminalBridgeFamily
public import NHBandPoisson.CrossoverContinuousShearConditionedLimit

/-! The Gaussian conditional law of a shear row is a measurable
kernel in both the preceding paths and the prescribed terminal value. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "E[" k "]" => EuclideanSpace ℝ (Fin k×Fin 2)
local notation "V[" k "]" => C(unitInterval,E[k])
local notation "Z[" k "]" => (X[k]×P)

theorem crossoverFreeCholeskyShearFiber_endpointCovariance (k : ℕ) (hk : 0<k)
    {T : ℝ} (hT : 0<T) :
    Continuous (fun x : Z[k] ↦ crossoverMatrixRowEndpointCrossMoment (crossoverFreeCholeskyShearFiber k hT x)) ∧
      ∀ x : Z[k], (crossoverMatrixRowEndpointCrossMoment (crossoverFreeCholeskyShearFiber k hT x) 1).PosDef := by
  let τ := 2*T/3
  let W (n : ℕ) := (n+1:ℝ)/τ
  have hτ : 0<τ := by unfold τ; positivity
  have hW (n : ℕ) : 0<W n := div_pos (by positivity) hτ
  have hRatio : Tendsto (fun n : ℕ ↦ (n+1:ℝ)/W n) atTop (𝓝 τ) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    unfold W
    field_simp
  have hTri (x : Z[k]) (u : unitInterval) := (crossoverTriangularShearWeight_lower_and_diag k (x,u)).1
  have hPos (x : Z[k]) (u : unitInterval) (i : Fin k) :
      0<(crossoverTriangularShearWeight k (x,u) i i).re := by
    rw [(crossoverTriangularShearWeight_lower_and_diag k (x,u)).2 i]
    exact Real.exp_pos _
  obtain ⟨Q, _, hQ, _, hC, hDef, _⟩ :=
    exists_crossoverCyclicComplexShear_fiber_covariance k hk
      (crossoverTriangularShearWeight k) (continuous_crossoverTriangularShearWeight k) hTri hPos
      (fun _ ↦ 0) (q₀:=0) (δ:=1) (τ:=τ) (by norm_num) (by norm_num) (by norm_num) le_rfl
      (fun _ ↦ le_rfl) (fun _ ↦ by norm_num) tendsto_const_nhds id tendsto_id W hW hτ hRatio
  have hTime : 3*(τ/2)/(2*(1-(0:ℝ)))=T/2 := by unfold τ; ring
  simp only [hTime] at hQ
  have hEq : Q=crossoverFreeCholeskyShearFiber k hT := by
    funext x
    exact tendsto_nhds_unique (hQ x) (tendsto_crossoverFreeCholeskyShearFiber k hT x)
  simpa only [hEq] using And.intro hC hDef

theorem continuous_crossoverPinnedCholeskyShearFiber (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T) :
    Continuous (fun p : Z[k]×E[k] ↦ crossoverPathTerminalBridgeLaw
      (crossoverFreeCholeskyShearFiber k hT p.1) p.2) := by
  obtain ⟨hC,hDef⟩ := crossoverFreeCholeskyShearFiber_endpointCovariance k hk hT
  exact continuous_crossoverPathTerminalBridgeLaw_family _ (continuous_crossoverFreeCholeskyShearFiber k hT)
    hC (fun x ↦ isUnit_iff_ne_zero.mpr (hDef x).det_pos.ne')

def crossoverPinnedCholeskyShearKernel (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T) :
    Kernel (Z[k]×E[k]) V[k] :=
  ⟨fun p ↦ (crossoverPathTerminalBridgeLaw (crossoverFreeCholeskyShearFiber k hT p.1) p.2:Measure V[k]),by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure BorelSpace.measurable_eq isPiSystem_isOpen
    intro G hG
    apply LowerSemicontinuous.measurable
    rw [lowerSemicontinuous_iff_le_liminf]
    intro x
    exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto
      (continuous_crossoverPinnedCholeskyShearFiber k hk hT).continuousAt hG⟩

instance crossoverPinnedCholeskyShearKernel_isMarkovKernel (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T) :
    IsMarkovKernel (crossoverPinnedCholeskyShearKernel k hk hT) where
  isProbabilityMeasure p := by
    change IsProbabilityMeasure
      (crossoverPathTerminalBridgeLaw (crossoverFreeCholeskyShearFiber k hT p.1) p.2:Measure V[k])
    infer_instance

def crossoverPinnedCholeskyRowKernel (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T) :
    Kernel (Z[k]×E[k]) X[k+1] :=
  (Kernel.id ×ₖ crossoverPinnedCholeskyShearKernel k hk hT).map
    (fun p ↦ crossoverQuadraticStateExtend k (p.1.1,p.2))

theorem crossoverPinnedCholeskyRowKernel_apply (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T)
    (x : Z[k]) (y : E[k]) :
    crossoverPinnedCholeskyRowKernel k hk hT (x,y)=
      (crossoverPathTerminalBridgeLaw (crossoverFreeCholeskyShearFiber k hT x) y:Measure V[k]).map
        (fun z ↦ crossoverQuadraticStateExtend k (x,z)) := by
  let F (p : (Z[k]×E[k])×V[k]) := crossoverQuadraticStateExtend k (p.1.1,p.2)
  have hF : Measurable F := (continuous_crossoverQuadraticStateExtend k).measurable.comp
    (measurable_fst.fst.prodMk measurable_snd)
  have hP : Measurable (Prod.mk (x,y) : V[k]→(Z[k]×E[k])×V[k]) := measurable_const.prodMk measurable_id
  unfold crossoverPinnedCholeskyRowKernel
  rw [Kernel.map_apply _ hF,Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod,Measure.map_map hF hP]
  rfl

instance crossoverPinnedCholeskyRowKernel_isMarkovKernel (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T) :
    IsMarkovKernel (crossoverPinnedCholeskyRowKernel k hk hT) where
  isProbabilityMeasure := fun ⟨x,y⟩ ↦ by
    rw [crossoverPinnedCholeskyRowKernel_apply]
    exact (Measure.isProbabilityMeasure_map_iff
      ((continuous_crossoverQuadraticStateExtend k).measurable.comp
        (measurable_const.prodMk measurable_id)).aemeasurable).mpr inferInstance

end NHBandPoisson
