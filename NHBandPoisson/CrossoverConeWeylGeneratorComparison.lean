module

public import NHBandPoisson.CrossoverConeActualChamberDensity
public import NHBandPoisson.CrossoverConeWeylAnalyticGenerator

/-! From a strictly ordered diagonal state, the actual and analytic
Weyl transitions agree to first order on compact smooth symmetric tests. -/

@[expose] public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => Fin k → ℝ
local notation "Y[" k "]" => CrossoverWeylChamber k
local notation "P[" k "]" => CrossoverPositiveCone k

def crossoverConeDiagonalState {k : ℕ} (x : X[k]) : P[k] :=
  ⟨Matrix.diagonal (fun i ↦ (Real.exp (x i) : ℂ)), by
    rw [Matrix.posDef_diagonal_iff]
    exact fun i ↦ Complex.pos_iff.mpr ⟨Real.exp_pos _,rfl⟩⟩

theorem crossoverPositiveConeCholeskyFactor_diagonalState (k : ℕ) (x : X[k+1]) :
    crossoverPositiveConeCholeskyFactor k (crossoverConeDiagonalState x) =
      Matrix.diagonal (fun i ↦ (Real.exp (x i / 2) : ℂ)) := by
  let A : M[k+1] := Matrix.diagonal (fun i ↦ (Real.exp (x i / 2) : ℂ))
  have hL : A.IsLowerTriangular := fun i j hij ↦ Matrix.diagonal_apply_ne _ hij.ne'
  have hD (i : Fin (k+1)) : 0 < A i i := by
    dsimp only [A]
    rw [Matrix.diagonal_apply_eq]
    exact Complex.pos_iff.mpr ⟨Real.exp_pos _,rfl⟩
  obtain ⟨p,hp⟩ := exists_crossoverCholeskyStateFromEndpoints_of_lower A hL hD
  have hA := congrArg Prod.snd hp
  have hP : crossoverPositiveConeCholeskyChart k p = crossoverConeDiagonalState x := by
    apply Subtype.ext
    rw [crossoverPositiveConeCholeskyChart_val,hA]
    change A*Aᴴ = Matrix.diagonal _
    unfold A
    rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [Pi.star_apply,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,← Real.exp_add,add_halves]
  unfold crossoverPositiveConeCholeskyFactor
  rw [← hP,MeasurableEquiv.symm_apply_apply]
  exact hA

set_option maxHeartbeats 2100000 in
theorem integral_crossoverFreeWeylConeChamberKernel_diagonalState {T : ℝ} (hT : 0 < T)
    (k : ℕ) (x : X[k+1]) (f : X[k+1] → ℝ) (hf : Measurable f) :
    let A : M[k+1] := Matrix.diagonal (fun i ↦ (Real.exp (x i / 2) : ℂ))
    (∫ z : Y[k+1], f z.val ∂crossoverFreeWeylConeChamberKernel k T (crossoverConeDiagonalState x)) =
      ∫ q : M[k+1], f (crossoverConeSortedLogSpectrum ((A*q)*Aᴴ))
        ∂(crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1]) := by
  intro A
  let P := crossoverConeDiagonalState x
  let K := crossoverFreeWeylConeKernel T k P
  let R (Q : P[k+1]) := crossoverConeChamberReadout (k+1) Q.val
  let H (Q : M[k+1]) := f (crossoverConeSortedLogSpectrum Q)
  let G := crossoverConeFactorCongruence A
  have hR : Measurable R := (measurable_crossoverConeChamberReadout (k+1)).comp measurable_subtype_coe
  have hF : Measurable (fun z : Y[k+1] ↦ f z.val) := hf.comp measurable_subtype_coe
  have hH : Measurable H := hf.comp (measurable_crossoverConeSortedLogSpectrum (k+1))
  have hG : Measurable G :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  have hK : K.map Subtype.val = ((crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1]).map G) := by
    unfold K
    rw [map_val_crossoverFreeWeylConeKernel hT k P,crossoverPositiveConeCholeskyFactor_diagonalState]
  have hLift : (∫ z : Y[k+1], f z.val ∂crossoverFreeWeylConeChamberKernel k T P) =
      ∫ Q : P[k+1], H Q.val ∂K := by
    unfold crossoverFreeWeylConeChamberKernel
    rw [Kernel.map_apply _ hR,integral_map hR.aemeasurable hF.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [ae_crossoverFreeWeylConeKernel_strictLogSpectrum hT k P] with Q hQ
    change f (crossoverConeChamberReadout (k+1) Q.val).val = H Q.val
    rw [crossoverConeChamberReadout_val hQ]
  rw [hLift,← integral_map measurable_subtype_coe.aemeasurable hH.aestronglyMeasurable,
    hK,integral_map hG.aemeasurable hH.aestronglyMeasurable]
  rfl

theorem tendsto_crossoverFreeWeylConeChamberKernel_sub_analytic (k : ℕ) (x : Y[k+1])
    (f : X[k+1] → ℝ) (hf : ContDiff ℝ 3 f) (hS : HasCompactSupport f)
    (hSym : ∀ y (σ : Equiv.Perm (Fin (k+1))), f (y ∘ σ) = f y) :
    Tendsto (fun T : ℝ ↦
      ((∫ y : Y[k+1], f y.val ∂crossoverFreeWeylConeChamberKernel k T (crossoverConeDiagonalState x.val)) -
        (∫ y : Y[k+1], f y.val ∂crossoverConeWeylChamberKernel (k+1) T x))/T)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨C,hB⟩ := hf.continuous.norm.bddAbove_range_of_hasCompactSupport hS.norm
  have hActual := tendsto_crossoverFreeWeylConeTerminalLaw_radial_generator k f
    x.property hf.contDiffAt hf.continuous.measurable (fun y ↦ hB ⟨y,rfl⟩)
  have hAnalytic := tendsto_crossoverConeWeylChamberKernel_generator f hf hS hSym x
  have h := hActual.sub hAnalytic
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hT₀ : 0 < T := hT
  simp only [dite_eq_left hT₀]
  rw [integral_crossoverFreeWeylConeChamberKernel_diagonalState hT₀ k x.val f hf.continuous.measurable]
  ring

end NHBandPoisson
