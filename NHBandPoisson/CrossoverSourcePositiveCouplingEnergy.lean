module

public import NHBandPoisson.CrossoverCoupledFramePairMoments
public import NHBandPoisson.HermitianMatrixCongruence

/-! Terminal closure of the positive field has bounded total squared
error after transferring the hierarchy's coordinates to matrices. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal

namespace NHBandPoisson

local notation "X[" k "]" => HermitianMatrixCoordinates k
local notation "U[" k "," n "]" => ((Fin n → X[k]) × (Fin (n+1) → X[k]))
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 4600000 in
theorem exists_crossoverSourcePositiveCoupling_energy (k : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ A ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ {n : ℕ}, 1 ≤ n → ∀ {q W : ℝ},
    0 ≤ q → q ≤ 1 - δ → 0 < W →
      let μ := crossoverHierarchicalFrameCoupling n q W k
      let X (z : U[k,n]) (i : Fin (n+1)) : M[k] := hermitianMatrixOfCoordinates
        (Real.sqrt W • ginibreFrameCloseCoordinates z.1 i)
      let Y (z : U[k,n]) (i : Fin (n+1)) : M[k] := hermitianMatrixOfCoordinates
        (Real.sqrt W • z.2 i)
      let E (z : U[k,n]) := ∑ i, ‖X z i - Y z i‖^2
      (Integrable E μ ∧ (∫ z, E z ∂μ) ≤ A) ∧
      (∀ i, Integrable (fun z ↦ ‖X z i‖^2) μ ∧ Integrable (fun z ↦ ‖Y z i‖^2) μ ∧
        (∫ z, ‖X z i‖^2 ∂μ) + (∫ z, ‖Y z i‖^2 ∂μ) ≤ B) := by
  let T : X[k] →L[ℝ] M[k] := (hermitianMatrixOfCoordinatesLinear k).toContinuousLinearMap
  have hT (u : X[k]) : T u = hermitianMatrixOfCoordinates u := rfl
  obtain ⟨C,hC,hLoss⟩ := exists_lintegral_crossoverHierarchicalFrameCouplingError_le hδ hδ' k
  obtain ⟨D,hD,hMom⟩ := exists_integral_crossoverCoupledFramePairPow_le hδ hδ' k 2 (by decide)
  let a := ENNReal.ofReal (‖T‖^2 * 4) * C
  have ha : a ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC
  refine ⟨a.toReal,ENNReal.toReal_nonneg,‖T‖^2*D,by positivity,?_⟩
  intro n hn q W hq hBulk hW μ X Y E
  let s := Real.sqrt W
  let X₀ (z : U[k,n]) (i : Fin (n+1)) := ginibreFrameCloseCoordinates z.1 i
  let Y₀ (z : U[k,n]) (i : Fin (n+1)) := z.2 i
  have hX₀ (i : Fin (n+1)) : Measurable (fun z ↦ X₀ z i) :=
    ((measurable_pi_apply i).comp measurable_ginibreFrameCloseCoordinates).comp measurable_fst
  have hY₀ (i : Fin (n+1)) : Measurable (fun z ↦ Y₀ z i) := (measurable_pi_apply i).comp measurable_snd
  have hTX (z : U[k,n]) (i : Fin (n+1)) : X z i = T (s • X₀ z i) := (hT _).symm
  have hTY (z : U[k,n]) (i : Fin (n+1)) : Y z i = T (s • Y₀ z i) := (hT _).symm
  have hX (i : Fin (n+1)) : Measurable (fun z ↦ X z i) := by
    simp_rw [hTX]
    exact T.continuous.measurable.comp ((continuous_const_smul s).measurable.comp (hX₀ i))
  have hY (i : Fin (n+1)) : Measurable (fun z ↦ Y z i) := by
    simp_rw [hTY]
    exact T.continuous.measurable.comp ((continuous_const_smul s).measurable.comp (hY₀ i))
  have hE : Measurable E := Finset.measurable_fun_sum _ fun i _ ↦ ((hX i).sub (hY i)).norm.pow_const 2
  have hPoint (z : U[k,n]) : E z ≤ (‖T‖^2 * 4) * crossoverFrameCouplingError s z := by
    unfold E crossoverFrameCouplingError
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hTX,hTY,← map_sub,← smul_sub]
    calc
      _ ≤ (‖T‖ * ‖s • (X₀ z i - Y₀ z i)‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
      _ = ‖T‖^2 * ‖s • (X₀ z i - Y₀ z i)‖^2 := mul_pow _ _ _
      _ ≤ _ := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa only [crossoverFrameCouplingSiteError, X₀, Y₀, show (2:ℝ)^2 = 4 by norm_num] using
          norm_crossoverFrameSite_pow_le (X₀ z i - Y₀ z i) s (by decide : 0 < 2)
  have hE' : (∫⁻ z, ENNReal.ofReal (E z) ∂μ) ≤ a := by
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal (‖T‖^2 * 4) * ENNReal.ofReal (crossoverFrameCouplingError s z) ∂μ := by
        apply lintegral_mono
        intro z
        change ENNReal.ofReal (E z) ≤ ENNReal.ofReal (‖T‖^2 * 4) * ENNReal.ofReal (crossoverFrameCouplingError s z)
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hPoint z)
      _ ≤ a := by
        rw [lintegral_const_mul _ (measurable_crossoverFrameCouplingError s).ennreal_ofReal]
        exact mul_le_mul' le_rfl (hLoss n hq hBulk hW)
  refine ⟨integrable_nonneg_le_toReal_of_lintegral_ofReal_le hE (fun z ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ha hE',?_⟩
  intro i
  have hF (z : U[k,n]) (u : X[k]) : ‖T (s • u)‖^2 ≤ ‖T‖^2 * ‖s • (u,u)‖^2 := by
    simpa only [mul_pow,Prod.norm_def,Prod.smul_fst,Prod.smul_snd,max_self] using
      pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (s • u)) 2
  obtain ⟨hIX,hIY,hB⟩ := hMom hn hq hBulk hW i i
  have hI₁ : Integrable (fun z ↦ ‖X z i‖^2) μ := by
    apply (hIX.const_mul (‖T‖^2)).mono' ((hX i).norm.pow_const 2).aestronglyMeasurable
    exact ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (sq_nonneg _),hTX]; exact hF z _
  have hI₂ : Integrable (fun z ↦ ‖Y z i‖^2) μ := by
    apply (hIY.const_mul (‖T‖^2)).mono' ((hY i).norm.pow_const 2).aestronglyMeasurable
    exact ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (sq_nonneg _),hTY]; exact hF z _
  refine ⟨hI₁,hI₂,?_⟩
  calc
    _ ≤ (∫ z, ‖T‖^2 * ‖s • (X₀ z i,X₀ z i)‖^2 ∂μ) +
        (∫ z, ‖T‖^2 * ‖s • (Y₀ z i,Y₀ z i)‖^2 ∂μ) :=
      add_le_add
        (integral_mono hI₁ (hIX.const_mul _) (fun z ↦ (congrArg (fun A : M[k] ↦ ‖A‖^2) (hTX z i)).le.trans (hF z _)))
        (integral_mono hI₂ (hIY.const_mul _) (fun z ↦ (congrArg (fun A : M[k] ↦ ‖A‖^2) (hTY z i)).le.trans (hF z _)))
    _ ≤ _ := by
      rw [integral_const_mul,integral_const_mul,← mul_add]
      exact mul_le_mul_of_nonneg_left hB (by positivity)

end NHBandPoisson
