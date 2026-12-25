module

public import NHBandPoisson.CrossoverGaussianWeightedRows

/-! Two adjacent filtered Gaussian steps can be represented by one
weighted history and an independent current innovation. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace NHBandPoisson

def crossoverBackwardWindowWeights {N : ℕ} (a b : ℝ) (j : Fin N) : ℝ :=
  b*a^(N-1-j.val)

def crossoverAdjacentWindowReadout {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : ℝ) (x : Fin (N+1)→E) : E×E :=
  let u := ∑ j : Fin N,crossoverBackwardWindowWeights a b j • x j.castSucc
  (u,b • x (Fin.last N)+a • u)

def crossoverAdjacentWindowReadoutCLM {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : ℝ) :
    (Fin (N+1)→E)→L[ℝ] E×E :=
  let U : (Fin (N+1)→E)→L[ℝ] E := ∑ j : Fin N,
    crossoverBackwardWindowWeights a b j • ContinuousLinearMap.proj j.castSucc
  U.prod (b • ContinuousLinearMap.proj (Fin.last N)+a • U)

theorem crossoverAdjacentWindowReadoutCLM_apply {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : ℝ) (x : Fin (N+1)→E) :
    crossoverAdjacentWindowReadoutCLM a b x=crossoverAdjacentWindowReadout a b x := by
  simp [crossoverAdjacentWindowReadoutCLM,crossoverAdjacentWindowReadout]

theorem exists_norm_comp_crossoverAdjacentWindowReadout_le {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E×E→ℝ) {d : ℕ} {C : ℝ} (hC : 0≤C)
    (hF : ∀ z,‖F z‖≤C*‖z‖^d) (a b : ℝ) :
    ∃ D : ℝ,0≤D ∧ ∀ x : Fin (N+1)→E,
      ‖F (crossoverAdjacentWindowReadout a b x)‖≤D*∑ j,‖x j‖^d := by
  let U := crossoverAdjacentWindowReadoutCLM (N:=N) (E:=E) a b
  refine ⟨C*‖U‖^d,by positivity,?_⟩
  intro x
  have hU : crossoverAdjacentWindowReadout a b x=U x := (crossoverAdjacentWindowReadoutCLM_apply a b x).symm
  have hN : ‖x‖^d≤∑ j,‖x j‖^d := by
    obtain ⟨j,hj⟩ := (IsGreatest.pi_norm x).1
    rw [← hj]
    exact Finset.single_le_sum (fun i _ ↦ pow_nonneg (norm_nonneg (x i)) _) (Finset.mem_univ j)
  rw [hU]
  calc
    _ ≤ C*‖U x‖^d := hF _
    _ ≤ C*(‖U‖*‖x‖)^d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (U.le_opNorm x) d) hC
    _ = (C*‖U‖^d)*‖x‖^d := by rw [mul_pow,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hN (by positivity)

theorem map_crossoverAdjacentWindowReadout_gaussian {I : Type*} [Fintype I]
    (N : ℕ) (a b : ℝ) :
    let γ := Measure.pi (fun _ : I ↦ gaussianReal 0 1)
    let r := Real.sqrt (∑ j : Fin N,(crossoverBackwardWindowWeights a b j)^2)
    (Measure.pi (fun _ : Fin (N+1) ↦ γ)).map
      (crossoverAdjacentWindowReadout a b (E:=I→ℝ)) =
    (γ.prod γ).map (fun x : (I→ℝ)×(I→ℝ) ↦ (r • x.2,b • x.1+(a*r) • x.2)) := by
  intro γ r
  let V := I→ℝ
  let P := Measure.pi (fun _ : Fin N ↦ γ)
  let Q := Measure.pi (fun _ : Fin (N+1) ↦ γ)
  let split : (Fin (N+1)→V) ≃ᵐ V×(Fin N→V) :=
    MeasurableEquiv.piFinSuccAbove (fun _ ↦ V) (Fin.last N)
  have hSplit : MeasurePreserving split Q (γ.prod P) :=
    measurePreserving_piFinSuccAbove (fun _ ↦ γ) (Fin.last N)
  let W (x : Fin N→V) := ∑ j,crossoverBackwardWindowWeights a b j • x j
  let S (x : V) := r • x
  let f (x : V×V) := (x.2,b • x.1+a • x.2)
  have hW : Measurable W := by
    apply Continuous.measurable
    apply continuous_finsetSum
    intro j _
    exact (continuous_apply (A:=fun _ : Fin N ↦ V) j).const_smul (crossoverBackwardWindowWeights a b j)
  have hS : Measurable S := (continuous_id.const_smul r).measurable
  have hf : Measurable f := (continuous_snd.prodMk
    ((continuous_fst.const_smul b).add (continuous_snd.const_smul a))).measurable
  have hMap : P.map W=γ.map S := map_gaussianPi_weightedRows (crossoverBackwardWindowWeights a b : Fin N→ℝ)
  have hF : crossoverAdjacentWindowReadout a b (E:=V)=(f ∘ Prod.map id W) ∘ split := by
    funext x
    simp [crossoverAdjacentWindowReadout,f,W,split,Function.comp_apply,
      MeasurableEquiv.piFinSuccAbove,Fin.init]
  have hProd : γ.prod (γ.map S)=(γ.prod γ).map (Prod.map id S) := by
    rw [← Measure.map_prod_map γ γ measurable_id hS,Measure.map_id]
  rw [hF,← Measure.map_map (hf.comp (measurable_id.prodMap hW)) hSplit.measurable,hSplit.map_eq]
  rw [← Measure.map_map hf (measurable_id.prodMap hW),
    ← Measure.map_prod_map γ P measurable_id hW,Measure.map_id,hMap,hProd,
    Measure.map_map hf (measurable_id.prodMap hS)]
  congr 1
  funext x
  change (r • x.2,b • x.1+a • (r • x.2))=(r • x.2,b • x.1+(a*r) • x.2)
  rw [smul_smul]

end NHBandPoisson
