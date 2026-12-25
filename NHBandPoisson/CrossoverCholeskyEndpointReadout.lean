module

public import NHBandPoisson.CrossoverCholeskyEndpointDensity
public import NHBandPoisson.CrossoverWeightedCholeskyLoop

/-! The terminal density kernel is supported on paths with the
terminal state prescribed by its diagonal and shear endpoints. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "S[" k "]" => (Fin k→ℝ)×M[k]
local notation "E[" k "]" => EuclideanSpace ℝ (Fin k×Fin 2)
local notation "V[" k "]" => C(unitInterval,E[k])
local notation "Y[" k "]" => crossoverCholeskyEndpointSpace k

private theorem ae_bind_of_ae_fibers {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {F : A→Measure B} (hF : Measurable F) {p : B→Prop}
    (hp : MeasurableSet {x | p x}) (h : ∀ᵐ a ∂μ, ∀ᵐ x ∂F a,p x) :
    ∀ᵐ x ∂μ.bind F,p x := by
  have hBad : MeasurableSet {x | ¬p x} := hp.compl
  rw [ae_iff,Measure.bind_apply hBad hF.aemeasurable]
  apply (lintegral_eq_zero_iff' ((Measure.measurable_coe hBad).comp hF).aemeasurable).mpr
  exact h.mono fun a ha ↦ ae_iff.mp ha

def crossoverCholeskyTerminalState (k : ℕ) (x : X[k]) : S[k] :=
  (x.1 1,x.2 1)

theorem continuous_crossoverCholeskyTerminalState (k : ℕ) :
    Continuous (crossoverCholeskyTerminalState k) :=
  ((continuous_eval_const (1:unitInterval)).comp continuous_fst).prodMk
    ((continuous_eval_const (1:unitInterval)).comp continuous_snd)

def crossoverCholeskyTerminalStateExtend (k : ℕ) (a : S[k]) (y : ℝ) (z : E[k]) : S[k+1] :=
  (Fin.snoc (α:=fun _ ↦ ℝ) a.1 y,
    (crossoverTriangularRowMatrix k (a.2,y,crossoverConjugateShearReadout z)).submatrix
      (finSumFinEquiv : Fin k⊕Fin 1≃Fin (k+1)).symm finSumFinEquiv.symm)

theorem continuous_crossoverCholeskyTerminalStateExtend (k : ℕ) :
    Continuous (fun p : S[k]×(ℝ×E[k]) ↦ crossoverCholeskyTerminalStateExtend k p.1 p.2.1 p.2.2) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last,Function.comp_def] using (continuous_fst.comp continuous_snd :
        Continuous (fun p : S[k]×(ℝ×E[k]) ↦ p.2.1))
    | cast i =>
      simpa only [Fin.snoc_castSucc,Function.comp_def] using ((continuous_apply i).comp continuous_fst.fst :
        Continuous (fun p : S[k]×(ℝ×E[k]) ↦ p.1.1 i))
  · have h : Continuous (fun p : S[k]×(ℝ×E[k]) ↦
        crossoverTriangularRowMatrix k (p.1.2,p.2.1,crossoverConjugateShearReadout p.2.2)) :=
      (continuous_crossoverTriangularRowMatrix k).comp
      (continuous_fst.snd.prodMk (continuous_snd.fst.prodMk
        ((continuous_crossoverConjugateShearReadout (k:=k)).comp continuous_snd.snd)))
    exact h.matrix_submatrix _ _

def crossoverCholeskyStateFromEndpoints : (k : ℕ)→Y[k]→S[k+1]
  | 0 => fun y ↦ (fun _ ↦ y,fun _ _ ↦ (Real.exp y:ℂ))
  | k+1 => fun p ↦ crossoverCholeskyTerminalStateExtend (k+1)
      (crossoverCholeskyStateFromEndpoints k p.1) p.2.1 p.2.2

theorem measurable_crossoverCholeskyStateFromEndpoints (k : ℕ) :
    Measurable (crossoverCholeskyStateFromEndpoints k) := by
  induction k with
  | zero =>
    change Measurable (fun y : ℝ ↦ ((fun _ : Fin 1 ↦ y),fun _ _ : Fin 1 ↦ (Real.exp y:ℂ)))
    exact (measurable_pi_iff.mpr fun _ ↦ measurable_id).prodMk <|
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
        Complex.continuous_ofReal.measurable.comp Real.continuous_exp.measurable
  | succ k ih =>
    exact (continuous_crossoverCholeskyTerminalStateExtend (k+1)).measurable.comp
      ((ih.comp measurable_fst).prodMk measurable_snd)

theorem ae_crossoverCholeskyDiagonalEndpointDensityKernel_endpoint {T : ℝ} (hT : 0<T) (v y : ℝ) :
    ∀ᵐ f ∂crossoverCholeskyDiagonalEndpointDensityKernel T v y,f 1=y := by
  let F (f : P) := f+y • unitIntervalTime
  have hF : Measurable F := measurable_id.add_const _
  have hS : MeasurableSet {f : P | f 1=y} :=
    measurableSet_eq_fun (continuous_eval_const (1:unitInterval)).measurable measurable_const
  rw [crossoverCholeskyDiagonalEndpointDensityKernel_apply,crossoverCholeskyDiagonalPinnedKernel_apply]
  apply Measure.ae_smul_measure
  apply (ae_map_iff hF.aemeasurable hS).mpr
  filter_upwards [ae_crossoverCholeskyDiagonalBridgeLaw_at_boundary hT.le (Or.inr rfl)] with b hb
  change b 1+y*(1:ℝ)=y
  simp [hb]

theorem ae_crossoverCholeskyRowEndpointDensityKernel_terminal {T : ℝ} (hT : 0<T) (k : ℕ)
    (hk : 0<k) (x : X[k]) (b : P) (z : E[k]) :
    ∀ᵐ y ∂crossoverCholeskyRowEndpointDensityKernel k hk hT ((x,b),z),
      crossoverCholeskyTerminalState (k+1) y=
        crossoverCholeskyTerminalStateExtend k (crossoverCholeskyTerminalState k x) (b 1) z := by
  let F (f : V[k]) := crossoverQuadraticStateExtend k ((x,b),f)
  let S := crossoverCholeskyTerminalState (k+1)
  let a := crossoverCholeskyTerminalStateExtend k (crossoverCholeskyTerminalState k x) (b 1) z
  have hF : Measurable F := (continuous_crossoverQuadraticStateExtend k).measurable.comp
    (measurable_const.prodMk measurable_id)
  have hS : MeasurableSet {y : X[k+1] | S y=a} :=
    (isClosed_eq (continuous_crossoverCholeskyTerminalState _) continuous_const).measurableSet
  rw [crossoverCholeskyRowEndpointDensityKernel_apply,crossoverPinnedCholeskyRowKernel_apply]
  apply Measure.ae_smul_measure
  change ∀ᵐ y ∂(crossoverPathTerminalBridgeLaw (crossoverFreeCholeskyShearFiber k hT (x,b)) z:Measure V[k]).map F,
    S y=a
  apply (ae_map_iff hF.aemeasurable hS).mpr
  filter_upwards [ae_crossoverPinnedCholeskyShearKernel_endpoint k hk hT (x,b) z] with f hf
  change crossoverCholeskyTerminalStateExtend k (crossoverCholeskyTerminalState k x) (b 1) (f 1)=a
  rw [hf]

theorem ae_crossoverCholeskyJointEndpointRowKernel_terminal {T : ℝ} (hT : 0<T) (k : ℕ)
    (hk : 0<k) (v : ℝ) (x : X[k]) (y : ℝ) (z : E[k]) :
    ∀ᵐ a ∂crossoverCholeskyJointEndpointRowKernel k hk hT v ((x,y),z),
      crossoverCholeskyTerminalState (k+1) a=
        crossoverCholeskyTerminalStateExtend k (crossoverCholeskyTerminalState k x) y z := by
  rw [crossoverCholeskyJointEndpointRowKernel_apply]
  have hF : Measurable (fun b : P ↦ crossoverCholeskyRowEndpointDensityKernel k hk hT ((x,b),z)) :=
    (crossoverCholeskyRowEndpointDensityKernel k hk hT).measurable.comp
      ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  apply ae_bind_of_ae_fibers hF
    (isClosed_eq (continuous_crossoverCholeskyTerminalState _) continuous_const).measurableSet
  filter_upwards [ae_crossoverCholeskyDiagonalEndpointDensityKernel_endpoint hT v y] with b hb
  simpa only [hb] using ae_crossoverCholeskyRowEndpointDensityKernel_terminal hT k hk x b z

theorem ae_crossoverCholeskyEndpointDensityKernel_terminal {T : ℝ} (hT : 0<T) (v : ℕ→ℝ) (k : ℕ)
    (p : Y[k]) :
    ∀ᵐ x ∂crossoverCholeskyEndpointDensityKernel hT v k p,
      crossoverCholeskyTerminalState (k+1) x=crossoverCholeskyStateFromEndpoints k p := by
  induction k with
  | zero =>
    let F (f : P) := (crossoverRankOneLogVector f,crossoverRankOnePositivePath f)
    let G := crossoverCholeskyTerminalState 1
    have hF : Measurable F :=
      (continuous_crossoverRankOneLogVector.prodMk continuous_crossoverRankOnePositivePath).measurable
    have hS : MeasurableSet {x : X[1] | G x=crossoverCholeskyStateFromEndpoints 0 p} :=
      (isClosed_eq (continuous_crossoverCholeskyTerminalState _) continuous_const).measurableSet
    change ∀ᵐ x ∂((crossoverCholeskyDiagonalEndpointDensityKernel T (v 0)).map F) p,
      G x=crossoverCholeskyStateFromEndpoints 0 p
    rw [Kernel.map_apply _ hF]
    apply (ae_map_iff hF.aemeasurable hS).mpr
    filter_upwards [ae_crossoverCholeskyDiagonalEndpointDensityKernel_endpoint hT (v 0) p] with f hf
    change ((fun _ : Fin 1 ↦ f 1),(fun _ _ : Fin 1 ↦ (Real.exp (f 1):ℂ)))=
      ((fun _ : Fin 1 ↦ p),(fun _ _ : Fin 1 ↦ (Real.exp p:ℂ)))
    rw [hf]
  | succ k ih =>
    let K := crossoverCholeskyJointEndpointRowKernel (k+1) (Nat.succ_pos k) hT (v (k+1))
    let F (x : X[k+1]) := K ((x,p.2.1),p.2.2)
    have hF : Measurable F := K.measurable.comp
      ((measurable_id.prodMk measurable_const).prodMk measurable_const)
    rw [crossoverCholeskyEndpointDensityKernel_succ_apply]
    apply ae_bind_of_ae_fibers hF
      (isClosed_eq (continuous_crossoverCholeskyTerminalState _) continuous_const).measurableSet
    filter_upwards [ih p.1] with x hx
    simpa only [hx,crossoverCholeskyStateFromEndpoints] using
      ae_crossoverCholeskyJointEndpointRowKernel_terminal hT (k+1) (Nat.succ_pos k) (v (k+1)) x p.2.1 p.2.2

theorem map_crossoverFreeCholeskyState_terminal {T : ℝ} (hT : 0<T) (v : ℕ→ℝ) (k : ℕ) :
    (crossoverFreeCholeskyState hT v k:Measure X[k+1]).map (crossoverCholeskyTerminalState (k+1))=
      ((crossoverCholeskyEndpointVolume k).withDensity
        (fun p ↦ (crossoverCholeskyEndpointDensityKernel hT v k p) Set.univ)).map
        (crossoverCholeskyStateFromEndpoints k) := by
  let K := crossoverCholeskyEndpointDensityKernel hT v k
  let A := crossoverCholeskyEndpointVolume k
  let F := crossoverCholeskyTerminalState (k+1)
  let G := crossoverCholeskyStateFromEndpoints k
  let d (p : Y[k]) := K p Set.univ
  have hF : Measurable F := (continuous_crossoverCholeskyTerminalState _).measurable
  have hG : Measurable G := measurable_crossoverCholeskyStateFromEndpoints k
  rw [← crossoverCholeskyEndpointDensityKernel_integrates hT v k]
  ext s hs
  change ((A.bind K).map F) s=((A.withDensity d).map G) s
  rw [Measure.map_apply hF hs,Measure.bind_apply (hF hs) K.measurable.aemeasurable,
    Measure.map_apply hG hs,withDensity_apply d (hG hs),
    ← lintegral_indicator (hG hs)]
  apply lintegral_congr
  intro p
  have h : F=ᵐ[K p] fun _ ↦ G p := ae_crossoverCholeskyEndpointDensityKernel_terminal hT v k p
  rw [← Measure.map_apply hF hs,Measure.map_congr h,Measure.map_const,Measure.smul_apply,smul_eq_mul]
  by_cases hp : G p∈s
  · simp [Measure.dirac_apply' _ hs,hp,d]
  · simp [Measure.dirac_apply' _ hs,hp,d]

end NHBandPoisson
