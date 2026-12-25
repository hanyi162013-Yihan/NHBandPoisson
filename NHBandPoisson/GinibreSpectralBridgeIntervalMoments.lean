module

public import NHBandPoisson.GinibreSpectralBridgePrefixMoments
public import NHBandPoisson.GinibreDyadicGroupProduct

/-! Every cut interval of the closed heat bridge has energy moments
at its own length scale. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)

theorem measurable_ginibreGroupIntervalProduct {G : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul₂ G] (L a b : ℕ) :
    Measurable (fun x : Fin L → G ↦ ginibreGroupIntervalProduct x a b) := by
  by_cases h : b≤L
  · have he : (fun x : Fin L → G ↦ ginibreGroupIntervalProduct x a b)=
        (fun x ↦ ginibreOrderedFinProduct (ginibreIntervalSlice x a b h)) := by
      funext x
      unfold ginibreGroupIntervalProduct
      rw [dite_eq_left h]
    rw [he]
    exact (measurable_ginibreOrderedFinProduct (b-a)).comp
      (measurable_pi_iff.mpr (fun i ↦ measurable_pi_apply (ginibreIntervalSite h i)))
  · have he : (fun x : Fin L → G ↦ ginibreGroupIntervalProduct x a b)=(fun _ ↦ 1) := by
      funext x
      unfold ginibreGroupIntervalProduct
      rw [dite_eq_right h]
    rw [he]
    exact measurable_const

set_option maxHeartbeats 3900000 in
theorem exists_ginibreSpectralHeatBridge_interval_energy_moments_le (k : ℕ) (hk : 0<k) :
    ∃ T : ℝ, 0<T ∧ ∀ j : ℕ, 0<j → ∃ C : ℝ, 0<C ∧ ∀ τ : ℝ, 0<τ →
      ∀ l a b : ℕ, a≤b → b≤l+1 → (l+1:ℝ)*τ≤T →
      (∫⁻ x : Fin (l+1) → G[k], ENNReal.ofReal
          ((ginibreAngularStepEnergy (ginibreGroupIntervalProduct x a b))^j)
          ∂ginibreSpectralHeatBridge k τ l)≤ENNReal.ofReal (C*((↑(b-a):ℝ)*τ)^j) := by
  obtain ⟨T,hT,hPre⟩ := exists_ginibreSpectralHeatBridge_prefix_energy_length_moments_le k hk
  refine ⟨T,hT,fun j hj ↦ ?_⟩
  obtain ⟨C,hC,h⟩ := hPre j
  refine ⟨C,hC,?_⟩
  intro τ hτ l a b hab hb hSmall
  let ν := ginibreSpectralHeatBridge k τ l
  let m := b-a
  have hE : ginibreAngularStepEnergy (1:G[k])=0 := by
    simp [ginibreAngularStepEnergy,ginibreHilbertSchmidtSq_eq_sum]
  by_cases hm : m=0
  · have he (x : Fin (l+1) → G[k]) : ginibreGroupIntervalProduct x a b=1 := by
      unfold ginibreGroupIntervalProduct
      rw [dite_eq_left hb]
      rw [← ginibreOrderedFinProduct_cast hm.symm (ginibreIntervalSlice x a b hb)]
      exact ginibreOrderedFinProduct_zero _
    simp_rw [he,hE,zero_pow hj.ne',ENNReal.ofReal_zero,lintegral_zero]
    exact zero_le
  · by_cases hFull : m=l+1
    · have ha : a=0 := by unfold m at hFull; omega
      have hbb : b=l+1 := by unfold m at hFull; omega
      subst a
      subst b
      have he (x : Fin (l+1) → G[k]) :
          ginibreGroupIntervalProduct x 0 (l+1)=ginibreOrderedFinProduct x := by
        unfold ginibreGroupIntervalProduct
        rw [dite_eq_left (le_refl (l+1))]
        have hSlice : ginibreIntervalSlice x 0 (l+1) (le_refl _) = x := by
          funext i
          apply congrArg x
          apply Fin.ext
          simp [ginibreIntervalSite]
        rw [hSlice]
      have he' : (fun x : Fin (l+1) → G[k] ↦ ENNReal.ofReal
          ((ginibreAngularStepEnergy (ginibreGroupIntervalProduct x 0 (l+1)))^j)) =ᵐ[ν] fun _ ↦ 0 := by
        filter_upwards [ae_ginibreSpectralHeatBridge_product_one k τ l] with x hx
        simp only [he,hx,hE,zero_pow hj.ne',ENNReal.ofReal_zero]
      rw [lintegral_congr_ae he',lintegral_zero]
      exact zero_le
    · have hm₀ : 0<m := Nat.pos_of_ne_zero hm
      have hmL : m≤l := by unfold m at *; omega
      let s : Fin (l+1) := ⟨a,by unfold m at hm₀; omega⟩
      let p : Fin m → Fin (l+1) := Fin.castLE (show m≤l+1 by omega)
      let f (x : Fin (l+1) → G[k]) := ENNReal.ofReal ((ginibreAngularStepEnergy
        (ginibreOrderedFinProduct (x ∘ p)))^j)
      have hf : Measurable f := ENNReal.measurable_ofReal.comp
        ((measurable_ginibreAngularStepEnergy.comp
          ((measurable_ginibreOrderedFinProduct m).comp
            (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (p i)))).pow_const _)
      have he (x : Fin (l+1) → G[k]) : ginibreGroupIntervalProduct x a b =
          ginibreOrderedFinProduct ((x ∘ finCycle s) ∘ p) := by
        unfold ginibreGroupIntervalProduct
        rw [dite_eq_left hb]
        congr 1
        funext i
        apply congrArg x
        apply Fin.ext
        unfold ginibreIntervalSite
        rw [finCycle_apply,Fin.val_add]
        change a+i.val=(i.val+a)%(l+1)
        rw [Nat.add_comm i.val a,Nat.mod_eq_of_lt (by have := i.isLt; unfold m at *; omega)]
      let μ := complexUnitaryHaar (Fin k)
      let : Measure.IsInvInvariant μ := ⟨(measurePreserving_inv_complexUnitaryHaar (I:=Fin k)).map_eq⟩
      have hRot := measurePreserving_ginibreNormalizedClosedBridge_windowRotate μ
        (ginibreSpectralHeatKernel k) (measurable_ginibreSpectralHeatKernel k τ) l s
      simp_rw [he]
      change (∫⁻ x, f (x ∘ finCycle s) ∂ν)≤_
      rw [show (∫⁻ x, f (x ∘ finCycle s) ∂ν)=(∫⁻ x, f x ∂ν) from hRot.lintegral_comp hf]
      exact h τ hτ l m hm₀ hmL hSmall

end NHBandPoisson
