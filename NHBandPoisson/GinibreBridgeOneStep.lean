module

public import NHBandPoisson.GinibreBridgeCyclicWindow
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! Every increment of the closed bridge has a law dominated by a
constant multiple of the one-step heat law. This also controls exits. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

set_option maxHeartbeats 1700000 in
theorem map_ginibreNormalizedUnitaryBridge_step_le_of_peak
    (k : ℕ) (p : ℝ → ComplexUnitary (Fin k) → ℝ≥0∞)
    (hMeas : ∀ t : ℝ, Measurable (p t))
    (hSG : ginibreKernelConvolutionSemigroup (complexUnitaryHaar (Fin k)) p)
    (hSym : ∀ t>0, ∀ a, p t a⁻¹=p t a) (hFinite : ∀ t>0, ∀ a, p t a≠⊤)
    {τ q c C : ℝ} (hτ : 0<τ) (hq : 0≤q) (hc : 0<c) (hC : 0≤C) (n : ℕ)
    (hUpper : (p ((n+1:ℝ)*τ) 1).toReal≤C/(((n+1:ℝ)*τ)^q))
    (hLower : c/((((1+n:ℕ)+1:ℝ)*τ)^q)≤(p (((1+n:ℕ)+1:ℝ)*τ) 1).toReal)
    (hProb : IsProbabilityMeasure ((complexUnitaryHaar (Fin k)).withDensity (p τ)))
    (s : Fin (1+n+1)) :
    let η := (complexUnitaryHaar (Fin k)).withDensity (p τ)
    let ν := ginibreNormalizedClosedBridge (complexUnitaryHaar (Fin k)) p τ (1+n)
    ν.map (Function.eval s) ≤ ENNReal.ofReal ((C/c)*3^q) • η := by
  intro η ν
  have : IsProbabilityMeasure η := hProb
  let G := ComplexUnitary (Fin k)
  apply Measure.le_iff.mpr
  intro A hA
  let I : G → ℝ≥0∞ := A.indicator 1
  let f (x : Fin 1 → G) := I (x 0)
  have hI : Measurable I := measurable_const.indicator hA
  have hf : Measurable f := hI.comp (measurable_pi_apply 0)
  have hW : ((1+n:ℕ)+1:ℝ)≤3*(n+1:ℝ) := by
    exact_mod_cast (show (1+n)+1 ≤ 3*(n+1) by omega)
  have hWin := lintegral_ginibreNormalizedUnitaryBridge_window_le_of_peak k p hMeas hSG hSym hFinite
    hτ hq hc hC 1 n hW hUpper hLower s f hf
  let e := ginibreCyclicWindowIndex (show 1 ≤ 1+n+1 by omega) s
  have he : e 0 = s := by
    unfold e ginibreCyclicWindowIndex
    rw [finCycle_apply,show Fin.castLE _ (0:Fin 1) = (0:Fin (1+n+1)) from Fin.ext rfl,zero_add]
  have hEval : MeasurePreserving (Function.eval 0) (Measure.pi (fun _ : Fin 1 ↦ η)) η :=
    measurePreserving_eval _ _
  have hRight : (∫⁻ x : Fin 1 → G, f x ∂Measure.pi (fun _ : Fin 1 ↦ η)) = η A := by
    exact (hEval.lintegral_comp hI).trans (lintegral_indicator_one hA)
  rw [Measure.smul_apply]
  calc
    _ = ∫⁻ u, I u ∂ν.map (Function.eval s) := (lintegral_indicator_one hA).symm
    _ = ∫⁻ x, f (x ∘ e) ∂ν := by
      rw [lintegral_map hI (measurable_pi_apply s)]
      apply lintegral_congr
      intro x
      change I (x s) = I (x (e 0))
      rw [he]
    _ ≤ _ := hWin.trans_eq (congrArg (fun v ↦ ENNReal.ofReal ((C/c)*3^q)*v) hRight)

theorem measure_ginibreBridge_any_exit_le
    {I G : Type*} [Fintype I] [MeasurableSpace G]
    (ν : Measure (I → G)) (η : Measure G) {D : ℝ≥0∞}
    (hDominated : ∀ s, ν.map (Function.eval s) ≤ D • η) {A : Set G} (hA : MeasurableSet A) :
    ν {x | ∃ i, x i ∉ A} ≤ (Fintype.card I:ℝ≥0∞)*D*η Aᶜ := by
  let E (i : I) : Set (I → G) := (Function.eval i : (I → G) → G) ⁻¹' Aᶜ
  have hE : {x : I → G | ∃ i, x i ∉ A} = ⋃ i, E i := by ext; simp [E]
  rw [hE]
  calc
    _ ≤ ∑' i, ν (E i) := MeasureTheory.measure_iUnion_le _
    _ = ∑ i, ν (E i) := tsum_fintype _
    _ ≤ ∑ _i : I, D*η Aᶜ := by
      apply Finset.sum_le_sum
      intro i _
      rw [show ν (E i) = (ν.map (Function.eval i)) Aᶜ from
        (Measure.map_apply (measurable_pi_apply i) hA.compl).symm]
      change (ν.map (Function.eval i)) Aᶜ ≤ (D • η) Aᶜ
      exact (Measure.le_iff.mp (hDominated i)) _ hA.compl
    _ = _ := by simp [nsmul_eq_mul,mul_assoc]

theorem ginibreBridgeStep_memLp_bounds
    {I G E : Type*} [MeasurableSpace G] [NormedAddCommGroup E]
    (ν : Measure (I → G)) (η : Measure G) {D p B : ℝ≥0∞}
    (hD : D ≠ ⊤) (i : I) (hDominated : ν.map (Function.eval i) ≤ D • η)
    (f : G → E) (hf : MemLp f p η) (hNorm : eLpNorm f p η ≤ B) :
    MemLp (fun x : I → G ↦ f (x i)) p ν ∧
      eLpNorm (fun x : I → G ↦ f (x i)) p ν ≤ D ^ (1/p).toReal * B := by
  have hL : MemLp f p (ν.map (Function.eval i)) := hf.of_measure_le_smul hD hDominated
  have hEval : MeasurePreserving (Function.eval i) ν (ν.map (Function.eval i)) :=
    ⟨measurable_pi_apply i,rfl⟩
  refine ⟨hL.comp_measurePreserving hEval,?_⟩
  change eLpNorm (f ∘ Function.eval i) p ν ≤ _
  rw [eLpNorm_comp_measurePreserving hL.aestronglyMeasurable hEval]
  exact (eLpNorm_le_of_measure_le_smul hDominated).trans (mul_le_mul_right hNorm _)

end NHBandPoisson
