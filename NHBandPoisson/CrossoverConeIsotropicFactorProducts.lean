module

public import NHBandPoisson.CrossoverConeWeylFactorIndependence
public import Mathlib.MeasureTheory.Group.Convolution

/-! Multiplying independent invertible factors preserves unitary
invariance of their Gram laws, even for triangular factors. -/

@[expose] public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Unitary
open scoped ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "U[" k "]" => ComplexUnitary (Fin k)
local notation "P[" k "]" => CrossoverPositiveCone k

theorem measurable_crossoverConeMatrixProduct (k : ℕ) :
    Measurable (fun p : M[k] × M[k] ↦ p.1*p.2) := by
  apply Measurable.of_eval_matrix
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun l _ ↦ measurable_fst.eval_matrix.mul measurable_snd.eval_matrix

local instance (k : ℕ) : MeasurableMul₂ M[k] := ⟨measurable_crossoverConeMatrixProduct k⟩

def crossoverConeGramReadout {k : ℕ} (A : M[k]) : M[k] := A*Aᴴ

theorem measurable_crossoverConeGramReadout (k : ℕ) : Measurable (crossoverConeGramReadout (k := k)) :=
  (continuous_id.matrix_mul continuous_id.matrix_conjTranspose).measurable

theorem crossoverConeGramReadout_mul {k : ℕ} (A B : M[k]) :
    crossoverConeGramReadout (A*B) = crossoverConeFactorCongruence A (crossoverConeGramReadout B) := by
  change (A*B)*(A*B)ᴴ = (A*(B*Bᴴ))*Aᴴ
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

private theorem exists_measurable_crossoverConeAmbientFactor (k : ℕ) :
    ∃ C : M[k+1] → M[k+1], Measurable C ∧ ∀ P : P[k+1], C P.val = crossoverPositiveConeCholeskyFactor k P := by
  have hP : MeasurableSet {P : M[k+1] | P.PosDef} := by
    have hS : {P : M[k+1] | P.PosDef} = {P : M[k+1] | P.PosSemidef} ∩ {P : M[k+1] | P.det ≠ 0} := by
      ext P
      exact ⟨fun h ↦ ⟨h.posSemidef,h.posSemidef.posDef_iff_det_ne_zero.mp h⟩,
        fun h ↦ h.1.posDef_iff_det_ne_zero.mpr h.2⟩
    rw [hS]
    exact (Matrix.posSemidef_is_closed (n := Fin (k+1)) (𝕜 := ℂ)).measurableSet.inter
      (isClosed_eq continuous_id.matrix_det continuous_const).measurableSet.compl
  have hC : Measurable (crossoverPositiveConeCholeskyFactor k) :=
    (continuous_crossoverCholeskyStateFromEndpoints k).snd.measurable.comp
      (crossoverPositiveConeCholeskyChart k).symm.measurable
  obtain ⟨C,hCm,hEq⟩ := (MeasurableEmbedding.subtype_coe hP).exists_measurable_extend hC (fun _ ↦ ⟨1⟩)
  exact ⟨C,hCm,congrFun hEq⟩

set_option maxHeartbeats 2600000 in
theorem map_crossoverConeGram_mconv_unitary_invariant (k : ℕ) (μ ν : Measure M[k+1])
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hUnit : ∀ᵐ A ∂μ, IsUnit A)
    (hμ : ∀ u : U[k+1], (μ.map crossoverConeGramReadout).map (crossoverConeFactorCongruence u.val) =
      μ.map crossoverConeGramReadout)
    (hν : ∀ u : U[k+1], (ν.map crossoverConeGramReadout).map (crossoverConeFactorCongruence u.val) =
      ν.map crossoverConeGramReadout) (u : U[k+1]) :
    ((μ ∗ₘ ν).map crossoverConeGramReadout).map (crossoverConeFactorCongruence u.val) =
      (μ ∗ₘ ν).map crossoverConeGramReadout := by
  obtain ⟨C,hC,hCeq⟩ := exists_measurable_crossoverConeAmbientFactor k
  let G : M[k+1] → M[k+1] := crossoverConeGramReadout
  let U := crossoverConeFactorCongruence u.val
  let K (p : M[k+1] × M[k+1]) := crossoverConeFactorCongruence p.1 (G p.2)
  have hG : Measurable G := measurable_crossoverConeGramReadout (k+1)
  have hU : Measurable U := measurable_crossoverConeFactorCongruence u.val
  have hK : Measurable K := by
    have hF : Measurable (fun p : M[k+1] × M[k+1] ↦ p.1 * G p.2) :=
      measurable_mul.comp (measurable_fst.prodMk (hG.comp measurable_snd))
    have hStar : Measurable (fun A : M[k+1] ↦ Aᴴ) := continuous_id.matrix_conjTranspose.measurable
    exact measurable_mul.comp (hF.prodMk (hStar.comp measurable_fst))
  apply Measure.ext_of_lintegral
  intro f hf
  let H (A : M[k+1]) := ∫⁻ B, f (K (A,B)) ∂ν
  have hH : Measurable H := (hf.comp hK).lintegral_prod_right'
  have hFiber (A : M[k+1]) (hA : IsUnit A) : H A = H (C (G A)) := by
    have hPD : (G A).PosDef := Matrix.PosDef.mul_conjTranspose_self A (Matrix.vecMul_injective_of_isUnit hA)
    have hGr : G A = G (C (G A)) := by
      have hP : C (G A) = crossoverPositiveConeCholeskyFactor k ⟨G A,hPD⟩ :=
        hCeq ⟨G A,hPD⟩
      rw [hP]
      exact (crossoverPositiveConeCholeskyFactor_gram k ⟨G A,hPD⟩).symm
    have h := map_crossoverConeFactorCongruence_eq_of_gram_eq (ν.map G) hν hA hGr
    have hI (A : M[k+1]) : (∫⁻ Q, f Q ∂(ν.map G).map (crossoverConeFactorCongruence A)) = H A := by
      have hM := measurable_crossoverConeFactorCongruence A
      have hFA : Measurable (fun Q : M[k+1] ↦ f (crossoverConeFactorCongruence A Q)) := hf.comp hM
      rw [lintegral_map hf hM,lintegral_map hFA hG]
    rw [← hI,← hI,h]
  have hFold (A B : M[k+1]) : G (A*B) = K (A,B) := crossoverConeGramReadout_mul A B
  have hConj (A B : M[k+1]) : U (G (A*B)) = K (u.val*A,B) := by
    rw [← hFold,Matrix.mul_assoc]
    exact (crossoverConeGramReadout_mul u.val (A*B)).symm
  have hTest : Measurable (fun Q : M[k+1] ↦ f (U (G Q))) := hf.comp (hU.comp hG)
  rw [lintegral_map hf hU,lintegral_map (show Measurable fun Q : M[k+1] ↦ f (U Q) from hf.comp hU) hG,
    lintegral_map hf hG,Measure.lintegral_mconv hTest,
    Measure.lintegral_mconv (show Measurable fun Q : M[k+1] ↦ f (G Q) from hf.comp hG)]
  simp_rw [hConj,hFold]
  change (∫⁻ A, H (u.val*A) ∂μ) = ∫⁻ A, H A ∂μ
  have hL : ∀ᵐ A ∂μ, H (u.val*A) = H (C (U (G A))) := by
    filter_upwards [hUnit] with A hA
    rw [hFiber (u.val*A) (Unitary.isUnit_coe.mul hA)]
    exact congrArg (H ∘ C) (crossoverConeGramReadout_mul u.val A)
  have hR : ∀ᵐ A ∂μ, H A = H (C (G A)) := hUnit.mono hFiber
  rw [lintegral_congr_ae hL,lintegral_congr_ae hR]
  have hHC : Measurable (fun Q ↦ H (C Q)) := hH.comp hC
  have hHCU : Measurable (fun Q ↦ H (C (U Q))) := hHC.comp hU
  rw [← lintegral_map hHCU hG,← lintegral_map hHC hU,hμ u,lintegral_map hHC hG]

end NHBandPoisson
