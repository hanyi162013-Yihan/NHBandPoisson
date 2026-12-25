module

public import NHBandPoisson.CrossoverConeActualMarkovKernel

/-! The cone transition is stochastically continuous and starts from
the identity kernel. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Topology

namespace NHBandPoisson

local notation "Y[" k "]" => crossoverCholeskyEndpointSpace k
local notation "X[" k "]" => C(unitInterval,Fin k → ℝ) × C(unitInterval,Fin k → Fin k → ℂ)
local notation "Z[" k "]" => X[k+1] × Y[k]
local notation "P[" k "]" => CrossoverPositiveCone k

theorem continuous_crossoverCholeskyEndpointScale_family (k : ℕ) :
    Continuous (fun p : ℝ × Y[k] ↦ crossoverCholeskyEndpointScale p.1 k p.2) := by
  induction k with
  | zero => exact continuous_fst.mul continuous_snd
  | succ k ih =>
    exact (ih.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
      ((continuous_fst.mul continuous_snd.snd.fst).prodMk (continuous_fst.smul continuous_snd.snd.snd))

theorem crossoverCholeskyEndpointScale_zero (k : ℕ) (p : Y[k]) :
    crossoverCholeskyEndpointScale 0 k p = crossoverCholeskyEndpointZero k := by
  induction k with
  | zero => exact zero_mul _
  | succ k ih =>
    simp only [crossoverCholeskyEndpointScale,crossoverCholeskyEndpointZero,zero_mul,zero_smul,ih]

theorem continuous_crossoverFreeCholeskyCoordinateLaw (v : ℕ → ℝ) (k : ℕ) :
    Continuous (fun T ↦ crossoverFreeCholeskyCoordinateLaw T v k) := by
  let G (p : ℝ × Z[k]) := crossoverCholeskyEndpointScale (Real.sqrt p.1) k p.2.2
  have hG : Continuous G := (continuous_crossoverCholeskyEndpointScale_family k).comp
    ((Real.continuous_sqrt.comp continuous_fst).prodMk continuous_snd.snd)
  exact (continuous_probabilityMeasure_map_family hG).comp
    (continuous_id.prodMk (continuous_crossoverFreeCholeskyTangentCoordinates v k))

theorem crossoverFreeCholeskyCoordinateLaw_zero (v : ℕ → ℝ) (k : ℕ) :
    crossoverFreeCholeskyCoordinateLaw 0 v k = diracProba (crossoverCholeskyEndpointZero k) := by
  unfold crossoverFreeCholeskyCoordinateLaw
  have h : crossoverCholeskyEndpointScale (Real.sqrt 0) k ∘ (Prod.snd : Z[k] → Y[k]) =
      fun _ ↦ crossoverCholeskyEndpointZero k := by
    funext p
    rw [Function.comp_apply,Real.sqrt_zero,crossoverCholeskyEndpointScale_zero]
  rw [h]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map,Measure.map_const,measure_univ,one_smul]
  rfl

theorem continuous_crossoverPositiveConeCholeskyChart (k : ℕ) :
    Continuous (crossoverPositiveConeCholeskyChart k) := by
  apply continuous_induced_rng.mpr
  have hEq : (fun p : Y[k] ↦ (crossoverPositiveConeCholeskyChart k p).val) =
      crossoverPositiveConeChartMap k := by
    funext p
    exact (crossoverPositiveConeCholeskyChart_val k p).trans
      (crossoverConeFromCholeskyStateFromEndpoints_eq_gram k p).symm
  change Continuous (fun p : Y[k] ↦ (crossoverPositiveConeCholeskyChart k p).val)
  rw [hEq]
  exact (continuous_crossoverConeFromCholeskyTerminalState (k+1)).comp
    (continuous_crossoverCholeskyStateFromEndpoints k)

def crossoverFreeWeylConeTransition (T : ℝ) (k : ℕ) (P : P[k+1]) : ProbabilityMeasure P[k+1] :=
  ⟨crossoverFreeWeylConeKernel T k P,inferInstance⟩

theorem crossoverFreeWeylConeTransition_eq (T : ℝ) (k : ℕ) (P : P[k+1]) :
    let e := crossoverPositiveConeCholeskyChart k
    let v (i : ℕ) := ((k:ℝ)-2*i)/4
    crossoverFreeWeylConeTransition T k P =
      (crossoverFreeCholeskyCoordinateTransition T v k (e.symm P)).map e := by
  intro e v
  apply ProbabilityMeasure.toMeasure_injective
  change crossoverFreeWeylConeKernel T k P = _
  unfold crossoverFreeWeylConeKernel
  change (Kernel.deterministic e e.measurable ∘ₖ (crossoverFreeCholeskyCoordinateKernel T v k ∘ₖ
    Kernel.deterministic e.symm e.symm.measurable)) P = _
  rw [Kernel.deterministic_comp_eq_map,Kernel.comp_deterministic_eq_comap,
    Kernel.map_apply _ e.measurable,Kernel.comap_apply,ProbabilityMeasure.toMeasure_map]
  rfl

theorem continuous_crossoverFreeWeylConeTransition_time (k : ℕ) (P : P[k+1]) :
    Continuous (fun T ↦ crossoverFreeWeylConeTransition T k P) := by
  let e := crossoverPositiveConeCholeskyChart k
  let v (i : ℕ) := ((k:ℝ)-2*i)/4
  let A := crossoverCholeskyEndpointLeftTranslate k (e.symm P)
  have hA : Continuous A := (continuous_crossoverCholeskyEndpointLeftTranslate k).comp
    (continuous_const.prodMk continuous_id)
  simp_rw [crossoverFreeWeylConeTransition_eq,crossoverFreeCholeskyCoordinateTransition]
  exact (ProbabilityMeasure.continuous_map (continuous_crossoverPositiveConeCholeskyChart k)).comp
    ((ProbabilityMeasure.continuous_map hA).comp (continuous_crossoverFreeCholeskyCoordinateLaw v k))

theorem crossoverFreeWeylConeTransition_zero (k : ℕ) (P : P[k+1]) :
    crossoverFreeWeylConeTransition 0 k P = diracProba P := by
  let e := crossoverPositiveConeCholeskyChart k
  let p := e.symm P
  have h0 : crossoverCholeskyEndpointLeftTranslate k p (crossoverCholeskyEndpointZero k) = p := by
    apply injective_crossoverCholeskyStateFromEndpoints_matrix k
    change (crossoverCholeskyStateFromEndpoints k
      (crossoverCholeskyEndpointLeftTranslate k p (crossoverCholeskyEndpointZero k))).2 =
        (crossoverCholeskyStateFromEndpoints k p).2
    rw [crossoverCholeskyEndpointLeftTranslate_matrix,crossoverCholeskyStateFromEndpoints_zero,Matrix.mul_one]
  rw [crossoverFreeWeylConeTransition_eq,crossoverFreeCholeskyCoordinateTransition,
    crossoverFreeCholeskyCoordinateLaw_zero]
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map]
  change ((Measure.dirac (crossoverCholeskyEndpointZero k)).map (crossoverCholeskyEndpointLeftTranslate k p)).map
    e = Measure.dirac P
  rw [Measure.map_dirac' (measurable_crossoverCholeskyEndpointLeftTranslate k p),h0,
    Measure.map_dirac' e.measurable]
  exact congrArg Measure.dirac (e.apply_symm_apply P)

theorem crossoverFreeWeylConeKernel_zero (k : ℕ) : crossoverFreeWeylConeKernel 0 k = Kernel.id := by
  ext P s hs
  have h := congrArg (fun μ : ProbabilityMeasure P[k+1] ↦ (μ:Measure P[k+1]))
    (crossoverFreeWeylConeTransition_zero k P)
  change crossoverFreeWeylConeKernel 0 k P = Measure.dirac P at h
  rw [h,Kernel.id_apply]

theorem crossoverFreeWeylConeKernel_semigroup_nonneg {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) (k : ℕ) :
    crossoverFreeWeylConeKernel T k ∘ₖ crossoverFreeWeylConeKernel S k =
      crossoverFreeWeylConeKernel (S+T) k := by
  rcases hS.eq_or_lt with hS | hS
  · subst S
    rw [crossoverFreeWeylConeKernel_zero,Kernel.comp_id,zero_add]
  · rcases hT.eq_or_lt with hT | hT
    · subst T
      rw [crossoverFreeWeylConeKernel_zero,Kernel.id_comp,add_zero]
    · exact crossoverFreeWeylConeKernel_semigroup hS hT k

end NHBandPoisson
