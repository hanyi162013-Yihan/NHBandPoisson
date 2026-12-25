module

public import NHBandPoisson.CrossoverCompactBridgePositiveTimeMoments
public import NHBandPoisson.GinibreSpectralBridgeErrors

/-! A proper window of a compact bridge at positive total time is
uniformly dominated by its independent heat steps. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

local notation "G[" j "]" => ComplexUnitary (Fin j)
local notation "H[" j "]" => complexUnitaryHaar (Fin j)

set_option maxHeartbeats 4200000 in
theorem exists_crossoverCompactBridge_window_bound (k : ℕ) {a b : ℝ}
    (ha : 0<a) (hab : a≤b) :
    ∃ D>0, ∀ (τ : ℝ), 0<τ → ∀ (m n : ℕ),
      ((m+n:ℕ)+1:ℝ)≤3*(n+1:ℝ) →
      a≤(n+1:ℝ)*τ → (((m+n:ℕ)+1:ℝ)*τ)≤b →
      ∀ (s : Fin (m+n+1)) (g : (Fin m → G[k]) → ℝ≥0∞),
      Measurable g →
      let η := H[k].withDensity (ginibreSpectralHeatKernel k τ)
      let e := ginibreCyclicWindowIndex (show m≤m+n+1 by omega) s
      (∫⁻ x, g (x ∘ e) ∂ginibreSpectralHeatBridge k τ (m+n)) ≤
        ENNReal.ofReal D*∫⁻ z,g z ∂Measure.pi (fun _ : Fin m ↦ η) := by
  let h (t : ℝ) := ginibreUnitaryHeatReal k t (1:G[k])
  have hCont : ContinuousOn h (Icc a b) := by
    intro t ht
    have hd := continuousAt_ginibreUnitaryHeatReal_joint k (t,(1:G[k])) (ha.trans_le ht.1)
    have hArg : ContinuousAt (fun t : ℝ ↦ (t,(1:G[k]))) t :=
      continuous_id.prodMk continuous_const |>.continuousAt
    exact (hd.comp (f:=fun s : ℝ ↦ (s,(1:G[k]))) hArg).continuousWithinAt
  obtain ⟨lo,hlo,hMin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hCont
  obtain ⟨hi,hhi,hMax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hCont
  have hPos (t : ℝ) (ht : t∈Icc a b) : 0<h t :=
    ENNReal.ofReal_pos.mp (ginibreSpectralHeatKernel_one_pos (k:=k) t (ha.trans_le ht.1))
  refine ⟨h hi/h lo,div_pos (hPos hi hhi) (hPos lo hlo),?_⟩
  intro τ hτ m n hWindow hRem hTime s f hf
  let r := (n+1:ℝ)*τ
  let t := (((m+n:ℕ)+1:ℝ)*τ)
  have hrt : r≤t := by
    dsimp only [r,t]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show n+1≤m+n+1 by omega)) hτ.le
  have hr : r ∈ Icc a b := ⟨hRem,hrt.trans hTime⟩
  have ht : t ∈ Icc a b := ⟨hRem.trans hrt,hTime⟩
  have hOne (u : ℝ) (hu : u∈Icc a b) :
      (ginibreSpectralHeatKernel k u 1).toReal=h u := by
    rw [ginibreSpectralHeatKernel,ENNReal.toReal_ofReal (hPos u hu).le]
  have hApply := lintegral_ginibreNormalizedUnitaryBridge_window_le_of_peak k
    (ginibreSpectralHeatKernel k) (measurable_ginibreSpectralHeatKernel k)
    (ginibreKernelConvolutionSemigroup_spectralHeat k) ginibreSpectralHeatKernel_inv
    (fun u _ g ↦ ginibreSpectralHeatKernel_ne_top k u g)
    hτ (q := 0) (c := h lo) (C := h hi) le_rfl (hPos lo hlo) (hPos hi hhi).le m n
    hWindow (by rw [show (n+1:ℝ)*τ=r from rfl,hOne r hr,Real.rpow_zero,div_one]; exact hMax hr)
    (by rw [show (((m+n:ℕ)+1:ℝ)*τ)=t from rfl,hOne t ht,Real.rpow_zero,div_one]; exact hMin ht)
    s f hf
  simpa only [ginibreSpectralHeatBridge,Real.rpow_zero,mul_one] using hApply

end NHBandPoisson
