module

public import NHBandPoisson.CrossoverConeFreePathTwoTimes
public import NHBandPoisson.CrossoverConeHeatTransitionDensity
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! The two-time cone path law is the Markov composition of its
interior-time law and the analytic heat transition density. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise ProbabilityTheory

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "V[" k "]" => Fin k → ℝ
local notation "Q[" k "]" => C(unitInterval,M[k])
local notation "X[" k "]" => C(unitInterval,Fin k → ℝ) × C(unitInterval,Fin k → Fin k → ℂ)

theorem measurableSet_crossoverPositiveCone (k : ℕ) : MeasurableSet {A : M[k] | A.PosDef} := by
  have h : {Q : M[k] | Q.PosDef} = {Q : M[k] | Q.PosSemidef} ∩ {Q : M[k] | Q.det ≠ 0} := by
    ext Q
    exact ⟨fun h ↦ ⟨h.posSemidef,h.posSemidef.posDef_iff_det_ne_zero.mp h⟩,
      fun h ↦ h.1.posDef_iff_det_ne_zero.mpr h.2⟩
  rw [h]
  exact (Matrix.posSemidef_is_closed (n := Fin k) (𝕜 := ℂ)).measurableSet.inter
    (isClosed_eq continuous_id.matrix_det continuous_const).measurableSet.compl

def crossoverPositiveConeLift {k : ℕ} (A : M[k]) : P[k] := by
  classical
  exact if h : A.PosDef then ⟨A,h⟩ else ⟨1,Matrix.PosDef.one⟩

theorem measurable_crossoverPositiveConeLift (k : ℕ) :
    Measurable (crossoverPositiveConeLift : M[k] → P[k]) := by
  classical
  apply Measurable.subtype_mk
  have h : (fun A : M[k] ↦ (crossoverPositiveConeLift A).val) =
      {A : M[k] | A.PosDef}.piecewise id (fun _ ↦ 1) := by
    funext A
    by_cases h : A.PosDef <;> simp [crossoverPositiveConeLift,h,Set.piecewise]
  change Measurable (fun A : M[k] ↦ (crossoverPositiveConeLift A).val)
  rw [h]
  exact measurable_id.piecewise (measurableSet_crossoverPositiveCone k) measurable_const

theorem crossoverPositiveConeLift_val {k : ℕ} {A : M[k]} (hA : A.PosDef) :
    (crossoverPositiveConeLift A).val = A := by
  classical
  simp [crossoverPositiveConeLift,hA]

theorem ae_crossoverFreeCholeskyTerminalLaw_isUnit {T : ℝ} (hT : 0<T) (v : ℕ → ℝ) (k : ℕ) :
    ∀ᵐ A ∂(crossoverFreeCholeskyTerminalLaw hT v k : Measure M[k+1]), IsUnit A := by
  let E (x : X[k+1]) : M[k+1] := x.2 1
  have hE : Measurable E := ((continuous_eval_const (1:unitInterval)).comp continuous_snd).measurable
  have hU : MeasurableSet {A : M[k+1] | IsUnit A} := by
    simp only [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    exact (isClosed_eq continuous_id.matrix_det continuous_const).measurableSet.compl
  change ∀ᵐ A ∂((crossoverFreeCholeskyState hT v k : Measure X[k+1]).map E), IsUnit A
  apply (ae_map_iff hE.aemeasurable hU).mpr
  filter_upwards [ae_crossoverFreeCholeskyState_fixed hT v k] with x hx
  apply (Matrix.isUnit_iff_isUnit_det (E x)).mpr
  change IsUnit (Matrix.det (x.2 1 : M[k+1]))
  rw [← hx 1]
  exact isUnit_det_crossoverPositiveShearPathWeight (k+1) (x,1)

theorem map_crossoverFreeWeylConeKernel_gram_eq_of_isUnit {T : ℝ} (hT : 0<T) (k : ℕ)
    (A : M[k+1]) (hA : IsUnit A) :
    (crossoverFreeWeylConeKernel T k (crossoverPositiveConeLift (A*Aᴴ))).map Subtype.val =
      (crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1]).map (crossoverConeFactorCongruence A) := by
  let P := crossoverPositiveConeLift (A*Aᴴ)
  let B := crossoverPositiveConeCholeskyFactor k P
  have hP := Matrix.PosDef.mul_conjTranspose_self A (Matrix.vecMul_injective_of_isUnit hA)
  have hB : P.val = B*Bᴴ := (crossoverPositiveConeCholeskyFactor_gram k P).symm
  have h : A*Aᴴ=B*Bᴴ := (crossoverPositiveConeLift_val hP).symm.trans hB
  rw [map_val_crossoverFreeWeylConeKernel hT k P]
  exact (map_crossoverConeFactorCongruence_eq_of_gram_eq
    (crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1])
    (map_crossoverFreeWeylConeTerminalLaw_unitary hT k) hA h).symm

set_option maxHeartbeats 3100000 in
theorem lintegral_crossoverFreeWeylConePathLaw_pair_terminal_heat {T : ℝ} (hT : 0<T)
    (k : ℕ) (u : unitInterval) (hu₀ : 0<u) (hu₁ : u<1)
    (f : M[k+1] × M[k+1] → ℝ≥0∞) (hf : Measurable f) :
    let S := T*((u:ℝ)-0)
    let R := T*(1-(u:ℝ))
    let I := crossoverConeDiagonalState (0 : V[k+1])
    (∫⁻ p : Q[k+1], f (p u,p 1) ∂(crossoverFreeWeylConePathLaw hT k : Measure Q[k+1])) =
      ∫⁻ P, ∫⁻ Q, crossoverConeHeatTransitionDensity k R P Q * f (P.val,Q)
        ∂crossoverConeInvariantVolume k ∂crossoverFreeWeylConeKernel S k I := by
  intro S R I
  let hS : 0<S := mul_pos hT (sub_pos.mpr hu₀)
  let hR : 0<R := mul_pos hT (sub_pos.mpr hu₁)
  let v (i : ℕ) := ((k:ℝ)-2*i)/4
  let A := (crossoverFreeCholeskyTerminalLaw hS v k : Measure M[k+1])
  let B := (crossoverFreeCholeskyTerminalLaw hR v k : Measure M[k+1])
  let G (Q : M[k+1]) := Q*Qᴴ
  let L (Q : M[k+1]) := crossoverPositiveConeLift (G Q)
  let X := crossoverFreeWeylConeKernel S k I
  let C := (crossoverFreeWeylConeKernel R k).map (Subtype.val : P[k+1] → M[k+1])
  let Z (p : M[k+1] × M[k+1]) := (G p.1,G (p.1*p.2))
  let E (p : Q[k+1]) := (p u,p 1)
  have hG : Measurable G := (continuous_id.matrix_mul continuous_id.matrix_conjTranspose).measurable
  have hL : Measurable L := (measurable_crossoverPositiveConeLift (k+1)).comp hG
  have hZ₂ : Measurable (fun p : M[k+1] × M[k+1] ↦ p.1*p.2) := by
    apply Measurable.of_eval_matrix
    intro i j
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun l _ ↦ measurable_fst.eval_matrix.mul measurable_snd.eval_matrix
  have hZ : Measurable Z := (hG.comp measurable_fst).prodMk (hG.comp hZ₂)
  have hE : Measurable E := (continuous_eval_const u).measurable.prodMk
    (continuous_eval_const (1:unitInterval)).measurable
  have hA : ∀ᵐ a ∂A, IsUnit a := ae_crossoverFreeCholeskyTerminalLaw_isUnit hS v k
  have hQ : A.map L = X := by
    have hm : MeasurableEmbedding (Subtype.val : P[k+1] → M[k+1]) :=
      MeasurableEmbedding.subtype_coe (measurableSet_crossoverPositiveCone (k+1))
    apply hm.map_injective
    rw [Measure.map_map measurable_subtype_coe hL]
    change (A.map (Subtype.val ∘ L)) =
      (crossoverFreeWeylConeKernel S k (crossoverConeDiagonalState (0:V[k+1]))).map Subtype.val
    rw [map_val_crossoverFreeWeylConeKernel_identity hS k,crossoverFreeWeylConeTerminalLaw_eq_gram_map,
      ProbabilityMeasure.toMeasure_map]
    apply Measure.map_congr
    filter_upwards [hA] with a ha
    exact crossoverPositiveConeLift_val
      (Matrix.PosDef.mul_conjTranspose_self a (Matrix.vecMul_injective_of_isUnit ha))
  have hPair := map_crossoverFreeWeylConePathLaw_pair_terminal hT k u hu₀ hu₁
  change (crossoverFreeWeylConePathLaw hT k : Measure Q[k+1]).map E = (A.prod B).map Z at hPair
  change (∫⁻ p, f (E p) ∂(crossoverFreeWeylConePathLaw hT k : Measure Q[k+1])) = _
  rw [← lintegral_map hf hE,hPair,lintegral_map hf hZ]
  change (∫⁻ z, (f ∘ Z) z ∂A.prod B) = _
  rw [lintegral_prod _ (hf.comp hZ).aemeasurable]
  let g (P : P[k+1]) := ∫⁻ Q, f (P.val,Q) ∂C P
  have hg : Measurable g := (hf.comp (measurable_subtype_coe.prodMap measurable_id)).lintegral_kernel_prod_right'
  calc
    _ = ∫⁻ a, g (L a) ∂A := by
      apply lintegral_congr_ae
      filter_upwards [hA] with a ha
      have haP := Matrix.PosDef.mul_conjTranspose_self a (Matrix.vecMul_injective_of_isUnit ha)
      have hLA : (L a).val = G a := crossoverPositiveConeLift_val haP
      have hGa : Measurable (fun Q : M[k+1] ↦ f (G a,Q)) :=
        hf.comp (measurable_const.prodMk measurable_id)
      unfold g C
      rw [Kernel.map_apply _ measurable_subtype_coe,map_crossoverFreeWeylConeKernel_gram_eq_of_isUnit hR k a ha,
        hLA,lintegral_map hGa (measurable_crossoverConeFactorCongruence a),
        crossoverFreeWeylConeTerminalLaw_eq_gram_map,ProbabilityMeasure.toMeasure_map]
      change _ = ∫⁻ Q, ((fun H ↦ f (G a,H)) ∘ crossoverConeFactorCongruence a) Q ∂(B.map G)
      rw [lintegral_map (hGa.comp (measurable_crossoverConeFactorCongruence a)) hG]
      apply lintegral_congr
      intro b
      change f (G a,(a*b)*(a*b)ᴴ) = f (G a,(a*(b*bᴴ))*aᴴ)
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = ∫⁻ P, g P ∂X := by rw [← lintegral_map hg hL,hQ]
    _ = _ := by
      apply lintegral_congr
      intro P
      unfold g C
      rw [Kernel.map_apply _ measurable_subtype_coe,map_val_crossoverFreeWeylConeKernel_eq_heatTransitionDensity hR k P]
      have hFP : Measurable (fun Q : M[k+1] ↦ f (P.val,Q)) :=
        hf.comp (measurable_const.prodMk measurable_id)
      exact lintegral_withDensity_eq_lintegral_mul _ (measurable_crossoverConeHeatTransitionDensity k R P) hFP

end NHBandPoisson
