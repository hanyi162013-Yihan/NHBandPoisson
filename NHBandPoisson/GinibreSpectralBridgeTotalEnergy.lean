module

public import NHBandPoisson.GinibreHeatStepExponentialEnergy
public import NHBandPoisson.GinibreSpectralBridgeExit
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Jensen's inequality bounds the exponential of the total chordal
energy at its natural scale on the entire closed heat bridge. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

local notation "G[" j "]" => ComplexUnitary (Fin j)
local notation "H[" j "]" => complexUnitaryHaar (Fin j)

set_option maxHeartbeats 2400000 in
theorem exists_ginibreSpectralHeatBridge_total_energy_exponential_le (k : ℕ) (hk : 0<k) :
    ∃ T a C : ℝ, 0<T ∧ 0<a ∧ 0<C ∧ ∀ τ : ℝ, 0<τ → ∀ l : ℕ, 1≤l →
      (l+1:ℝ)*τ≤T →
      (∫⁻ x, ENNReal.ofReal (Real.exp (a*(∑ i : Fin (l+1), ginibreAngularStepEnergy (x i))/
          ((l+1:ℝ)*τ)))
        ∂ginibreSpectralHeatBridge k τ l) ≤ ENNReal.ofReal C := by
  obtain ⟨T₁,a,A,hT₁,ha,hA,hE⟩ := exists_ginibreSpectralHeatStep_exponentialEnergy_le k hk
  obtain ⟨T₂,B,hT₂,hB,hMarginal⟩ := exists_ginibreSpectralHeatBridge_step_bound k
  refine ⟨min T₁ T₂,a,B*A,lt_min hT₁ hT₂,ha,mul_pos hB hA,?_⟩
  intro τ hτ l hl hSmall
  let L : ℝ := l+1
  let μ := (H[k]).withDensity (ginibreSpectralHeatKernel k τ)
  let ν := ginibreSpectralHeatBridge k τ l
  let f (u : G[k]) := ENNReal.ofReal (Real.exp (a*ginibreAngularStepEnergy u/τ))
  have hL : 0<L := by unfold L; positivity
  have hτT : τ≤T₁ := by
    have hL₁ : 1≤L := le_add_of_nonneg_left (Nat.cast_nonneg _)
    exact ((one_mul τ).symm.le.trans (mul_le_mul_of_nonneg_right hL₁ hτ.le)).trans
      (hSmall.trans (min_le_left _ _))
  have hf : Measurable f :=
    ENNReal.measurable_ofReal.comp ((measurable_ginibreAngularStepEnergy.const_mul a).div_const τ).exp
  have hOne (i : Fin (l+1)) : (∫⁻ x, f (x i) ∂ν)≤ENNReal.ofReal (B*A) := by
    have hEval : Measurable (Function.eval i : (Fin (l+1) → G[k]) → G[k]) := measurable_pi_apply i
    rw [← show (∫⁻ u, f u ∂ν.map (Function.eval i))=∫⁻ x, f (x i) ∂ν from lintegral_map hf hEval]
    calc
      _ ≤ ∫⁻ u, f u ∂ENNReal.ofReal B • μ := lintegral_mono' (hMarginal τ hτ l hl
        (hSmall.trans (min_le_right _ _)) i) le_rfl
      _ ≤ _ := by
        rw [lintegral_smul_measure,smul_eq_mul,ENNReal.ofReal_mul hB.le]
        exact mul_le_mul' le_rfl (hE τ hτ hτT)
  have hWeights : (∑ _ : Fin (l+1), L⁻¹)=1 := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    exact mul_inv_cancel₀ hL.ne'
  let g (i : Fin (l+1)) (x : Fin (l+1) → G[k]) := ENNReal.ofReal L⁻¹*f (x i)
  have hg (i : Fin (l+1)) : Measurable (g i) :=
    measurable_const.mul (hf.comp (measurable_pi_apply i))
  have hp (x : Fin (l+1) → G[k]) :
      ENNReal.ofReal (Real.exp (a*(∑ i, ginibreAngularStepEnergy (x i))/(L*τ)))≤∑ i, g i x := by
    have hj := ConvexOn.map_sum_le convexOn_exp
      (t:=Finset.univ) (w:=fun _ : Fin (l+1) ↦ L⁻¹)
      (p:=fun i ↦ a*ginibreAngularStepEnergy (x i)/τ)
      (fun _ _ ↦ inv_nonneg.mpr hL.le) hWeights (fun _ _ ↦ mem_univ _)
    simp only [smul_eq_mul] at hj
    have he : (∑ i : Fin (l+1), L⁻¹*(a*ginibreAngularStepEnergy (x i)/τ))=
        a*(∑ i : Fin (l+1), ginibreAngularStepEnergy (x i))/(L*τ) := by
      calc
        _ = ∑ i : Fin (l+1), (L⁻¹*a/τ)*ginibreAngularStepEnergy (x i) :=
          Finset.sum_congr rfl (fun _ _ ↦ by ring_nf)
        _ = _ := by rw [← Finset.mul_sum]; ring
    rw [he] at hj
    refine (ENNReal.ofReal_le_ofReal hj).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (inv_nonneg.mpr hL.le) (Real.exp_nonneg _))]
    apply Finset.sum_congr rfl
    intro i _
    exact ENNReal.ofReal_mul (inv_nonneg.mpr hL.le)
  refine (lintegral_mono hp).trans ?_
  rw [lintegral_finsetSum Finset.univ (fun i _ ↦ hg i)]
  calc
    _ ≤ ∑ _ : Fin (l+1), ENNReal.ofReal L⁻¹*ENNReal.ofReal (B*A) := by
      apply Finset.sum_le_sum
      intro i _
      unfold g
      have hFi : Measurable (fun x : Fin (l+1) → G[k] ↦ f (x i)) :=
        hf.comp (measurable_pi_apply i)
      rw [lintegral_const_mul _ hFi]
      exact mul_le_mul' le_rfl (hOne i)
    _ = _ := by
      rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ inv_nonneg.mpr hL.le),hWeights,
        ENNReal.ofReal_one,one_mul]

end NHBandPoisson
