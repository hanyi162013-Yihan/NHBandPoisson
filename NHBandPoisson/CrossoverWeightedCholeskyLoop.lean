module

public import NHBandPoisson.CrossoverCholeskyPinnedShearStart
public import NHBandPoisson.CrossoverCholeskyRowEndpointDisintegration
public import NHBandPoisson.CrossoverCholeskyDiagonalBridgeProjection

/-! The weighted cyclic Cholesky reference is supported on paths
starting and ending at the identity. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped ProbabilityTheory Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "E[" k "]" => EuclideanSpace ℝ (Fin k×Fin 2)
local notation "V[" k "]" => C(unitInterval,E[k])
local notation "Z[" k "]" => (X[k]×P)

theorem ae_crossoverCholeskyDiagonalBridgeLaw_at_boundary {T : ℝ} (hT : 0≤T)
    {t : unitInterval} (ht : t=0 ∨ t=1) :
    ∀ᵐ f ∂(crossoverCholeskyDiagonalBridgeLaw T:Measure P),f t=0 := by
  let F (f : P) := (1/2:ℝ) • f
  have hF : Measurable F := by unfold F; fun_prop
  have hS : MeasurableSet {f : P | f t=0} :=
    measurableSet_eq_fun (continuous_eval_const t).measurable measurable_const
  have h : ∀ᵐ f ∂(crossoverBrownianBridgePathLaw T:Measure P), f t=0 := by
    rcases ht with rfl | rfl
    · exact ae_crossoverBrownianBridgePathLaw_eval_zero hT
    · exact ae_crossoverBrownianBridgePathLaw_eval_one hT
  change ∀ᵐ f ∂((crossoverBrownianBridgePathLaw T:Measure P).map F),f t=0
  apply (ae_map_iff hF.aemeasurable hS).mpr
  filter_upwards [h] with f hf
  change (1/2:ℝ)*f t=0
  simp [hf]

theorem ae_crossoverWeightedCholeskyRowKernel_at_boundary (k : ℕ) (hk : 0<k) {T : ℝ}
    (hT : 0<T) {t : unitInterval} (ht : t=0 ∨ t=1) (x : Z[k])
    (hx : crossoverCholeskyStateEvalAtIdentity k t x.1) (hb : x.2 t=0) :
    ∀ᵐ z ∂crossoverWeightedCholeskyRowKernel k hk hT x,
      crossoverCholeskyStateEvalAtIdentity (k+1) t z := by
  let F (f : V[k]) := crossoverQuadraticStateExtend k (x,f)
  let Q := crossoverPathTerminalBridgeLaw (crossoverFreeCholeskyShearFiber k hT x) (0:E[k])
  have hF : Measurable F := (continuous_crossoverQuadraticStateExtend k).measurable.comp
    (measurable_const.prodMk measurable_id)
  have h : ∀ᵐ f ∂(Q:Measure V[k]),f t=0 := by
    rcases ht with rfl | rfl
    · exact ae_crossoverPinnedCholeskyShearKernel_start k hk hT x 0
    · exact ae_crossoverPinnedCholeskyShearKernel_endpoint k hk hT x 0
  rw [crossoverWeightedCholeskyRowKernel_apply,crossoverPinnedCholeskyRowKernel_apply]
  apply Measure.ae_smul_measure
  change ∀ᵐ z ∂(Q:Measure V[k]).map F,crossoverCholeskyStateEvalAtIdentity (k+1) t z
  apply (ae_map_iff hF.aemeasurable (measurableSet_crossoverCholeskyStateEvalAtIdentity (k+1) t)).mpr
  exact h.mono (fun f hf ↦ crossoverCholeskyStateEvalAtIdentity_extend k t x.1 hx x.2 hb f hf)

theorem ae_crossoverWeightedCholeskyState_at_boundary {T : ℝ} (hT : 0<T) (k : ℕ)
    {t : unitInterval} (ht : t=0 ∨ t=1) :
    ∀ᵐ z ∂crossoverWeightedCholeskyState hT k,crossoverCholeskyStateEvalAtIdentity (k+1) t z := by
  let B := crossoverCholeskyDiagonalBridgeLaw T
  have hB := ae_crossoverCholeskyDiagonalBridgeLaw_at_boundary hT.le ht
  induction k with
  | zero =>
    let F (f : P) := (crossoverRankOneLogVector f,crossoverRankOnePositivePath f)
    have hF : Continuous F := continuous_crossoverRankOneLogVector.prodMk continuous_crossoverRankOnePositivePath
    change ∀ᵐ z ∂(B:Measure P).map F,crossoverCholeskyStateEvalAtIdentity 1 t z
    apply (ae_map_iff hF.measurable.aemeasurable (measurableSet_crossoverCholeskyStateEvalAtIdentity 1 t)).mpr
    filter_upwards [hB] with f hf
    constructor
    · change (fun _ : Fin 1 ↦ f t)=0
      rw [hf]
      rfl
    · ext i j
      have hij : i=j := Subsingleton.elim _ _
      subst j
      change (Real.exp (f t):ℂ)=(1:M[1]) i i
      simp [hf]
  | succ k ih =>
    let μ := crossoverWeightedCholeskyState hT k
    let K := crossoverWeightedCholeskyRowKernel (k+1) (Nat.succ_pos k) hT
    have hProd : ∀ᵐ x ∂μ.prod (B:Measure P),
        crossoverCholeskyStateEvalAtIdentity (k+1) t x.1 ∧ x.2 t=0 := by
      have hS : MeasurableSet {x : Z[k+1] | crossoverCholeskyStateEvalAtIdentity (k+1) t x.1 ∧ x.2 t=0} :=
        (measurable_fst (measurableSet_crossoverCholeskyStateEvalAtIdentity (k+1) t)).inter
          (measurableSet_eq_fun ((continuous_eval_const t).measurable.comp measurable_snd) measurable_const)
      apply (Measure.ae_prod_iff_ae_ae hS).mpr
      filter_upwards [ih] with x hx
      exact hB.mono (fun _ hb ↦ ⟨hx,hb⟩)
    let S := {z : X[k+2] | ¬crossoverCholeskyStateEvalAtIdentity (k+2) t z}
    have hS : MeasurableSet S := (measurableSet_crossoverCholeskyStateEvalAtIdentity (k+2) t).compl
    change ∀ᵐ z ∂(μ.prod (B:Measure P)).bind K,crossoverCholeskyStateEvalAtIdentity (k+2) t z
    rw [ae_iff,Measure.bind_apply hS K.measurable.aemeasurable]
    apply (lintegral_eq_zero_iff' (K.measurable_coe hS).aemeasurable).mpr
    filter_upwards [hProd] with x hx
    exact ae_iff.mp (ae_crossoverWeightedCholeskyRowKernel_at_boundary (k+1) (Nat.succ_pos k) hT ht x hx.1 hx.2)

theorem ae_crossoverWeightedCholeskyState_loop {T : ℝ} (hT : 0<T) (k : ℕ) :
    ∀ᵐ z ∂crossoverWeightedCholeskyState hT k,
      crossoverCholeskyStateEvalAtIdentity (k+1) 0 z ∧
        crossoverCholeskyStateEvalAtIdentity (k+1) 1 z :=
  (ae_crossoverWeightedCholeskyState_at_boundary hT k (Or.inl rfl)).and
    (ae_crossoverWeightedCholeskyState_at_boundary hT k (Or.inr rfl))

theorem ae_crossoverWeightedCholeskyConePath_loop {T : ℝ} (hT : 0<T) (k : ℕ) :
    ∀ᵐ p ∂(crossoverWeightedCholeskyState hT k).map (crossoverCholeskyConeReadout (k+1)),
      p 0=(1:M[k+1]) ∧ p 1=(1:M[k+1]) := by
  have hS : MeasurableSet {p : C(unitInterval,M[k+1]) | p 0=(1:M[k+1]) ∧ p 1=(1:M[k+1])} :=
    ((isClosed_eq (continuous_eval_const (0:unitInterval)) continuous_const).inter
      (isClosed_eq (continuous_eval_const (1:unitInterval)) continuous_const)).measurableSet
  apply (ae_map_iff (continuous_crossoverCholeskyConeReadout _).measurable.aemeasurable hS).mpr
  filter_upwards [ae_crossoverWeightedCholeskyState_loop hT k] with x hx
  exact ⟨crossoverCholeskyConeReadout_evalAtIdentity (k+1) 0 x hx.1,
    crossoverCholeskyConeReadout_evalAtIdentity (k+1) 1 x hx.2⟩

end NHBandPoisson
