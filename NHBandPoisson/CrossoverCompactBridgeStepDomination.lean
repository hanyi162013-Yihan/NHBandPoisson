module

public import NHBandPoisson.CrossoverCompactBridgeSchedule
public import NHBandPoisson.GinibreBridgeOneStep

/-! At positive total diffusion time each bridge step is uniformly
dominated by the free heat step of the same duration. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

theorem exists_crossoverCompactHeat_return_bounds (k : ℕ) {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    ∃ c>0,∃ C>0,∀ u∈Icc a b,c≤(ginibreSpectralHeatKernel k u 1).toReal ∧
      (ginibreSpectralHeatKernel k u 1).toReal≤C := by
  let h (u : ℝ) := ginibreUnitaryHeatReal k u (1:G[k])
  have hCont : ContinuousOn h (Icc a b) := by
    intro u hu
    have hd := continuousAt_ginibreUnitaryHeatReal_joint k (u,(1:G[k])) (ha.trans_le hu.1)
    exact (hd.comp (f:=fun d : ℝ ↦ (d,(1:G[k])))
      (continuous_id.prodMk continuous_const).continuousAt).continuousWithinAt
  obtain ⟨lo,hlo,hLow⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hCont
  obtain ⟨hi,hhi,hHigh⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hCont
  have hPos (u : ℝ) (hu : u∈Icc a b) : 0<h u :=
    ENNReal.ofReal_pos.mp (ginibreSpectralHeatKernel_one_pos (k:=k) _ (ha.trans_le hu.1))
  refine ⟨h lo,hPos lo hlo,h hi,hPos hi hhi,fun u hu ↦ ?_⟩
  rw [ginibreSpectralHeatKernel,ENNReal.toReal_ofReal (hPos u hu).le]
  exact ⟨hLow hu,hHigh hu⟩

set_option maxHeartbeats 12000000 in
theorem exists_crossoverCompactBridge_step_le (k : ℕ) {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    ∃ D>0,∀ {t : ℝ},0<t → ∀ n : ℕ,a≤(n+2:ℝ)*t → (n+2:ℝ)*t≤b →
      ∀ i : Fin (1+n+1),
        (ginibreSpectralHeatBridge k t (1+n)).map (Function.eval i) ≤
          ENNReal.ofReal D • (H[k]).withDensity (ginibreSpectralHeatKernel k t) := by
  obtain ⟨c,hc,C,hC,hBounds⟩ := exists_crossoverCompactHeat_return_bounds k
    (show 0<a/2 by positivity) (show a/2≤b by linarith only [ha,hab])
  refine ⟨C/c,div_pos hC hc,?_⟩
  intro t ht n hA hB i
  let R := (n+1:ℝ)*t
  let T := (n+2:ℝ)*t
  have hRT : R≤T := by dsimp only [R,T]; nlinarith only [ht]
  have hRT₂ : T≤2*R := by dsimp only [R,T]; nlinarith only [ht,Nat.cast_nonneg (α:=ℝ) n]
  have hRi : R∈Icc (a/2) b := ⟨by linarith only [hA,hRT₂],hRT.trans hB⟩
  have hTi : T∈Icc (a/2) b := ⟨hRi.1.trans hRT,hB⟩
  have hu := (hBounds R hRi).2
  have hl := (hBounds T hTi).1
  have hCast : (((1+n:ℕ)+1:ℝ)*t)=T := by dsimp only [T]; push_cast; ring
  have h := map_ginibreNormalizedUnitaryBridge_step_le_of_peak
    k (ginibreSpectralHeatKernel k) (measurable_ginibreSpectralHeatKernel k)
    (ginibreKernelConvolutionSemigroup_spectralHeat k) ginibreSpectralHeatKernel_inv
    (fun t _ u ↦ ginibreSpectralHeatKernel_ne_top k t u)
    ht (q:=0) (by norm_num) hc hC.le n
    (by simpa only [R,Real.rpow_zero,div_one] using hu)
    (by simpa only [hCast,Real.rpow_zero,div_one] using hl)
    (isProbabilityMeasure_ginibreSpectralHeatStep k t ht) i
  simpa only [ginibreSpectralHeatBridge,Real.rpow_zero,mul_one] using h

set_option maxHeartbeats 12000000 in
theorem exists_crossoverCompactBridge_step_sixth_le (k : ℕ) {a b A : ℝ}
    (ha : 0<a) (hab : a≤b) (hA : 0<A)
    {E : Type*} [NormedAddCommGroup E] (f : G[k]→E)
    (hf : ∀ t : ℝ,0<t → t≤1 →
      let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
      MemLp f 6 η ∧ eLpNorm f 6 η≤ENNReal.ofReal (A*Real.sqrt t)) :
    ∃ B>0,∀ {t : ℝ},0<t → t≤1 → ∀ n : ℕ,a≤(n+2:ℝ)*t → (n+2:ℝ)*t≤b →
      ∀ i : Fin (1+n+1),
        let ν := ginibreSpectralHeatBridge k t (1+n)
        MemLp (fun x ↦ f (x i)) 6 ν ∧
          eLpNorm (fun x ↦ f (x i)) 6 ν≤ENNReal.ofReal (B*Real.sqrt t) := by
  obtain ⟨D,hD,hStep⟩ := exists_crossoverCompactBridge_step_le k ha hab
  let B := max 1 D*A
  have hB : 0<B := mul_pos (zero_lt_one.trans_le (le_max_left _ _)) hA
  refine ⟨B,hB,?_⟩
  intro t ht ht₁ n h₁ h₂ i ν
  obtain ⟨hMem,hNorm⟩ := hf t ht ht₁
  obtain ⟨hLp,hU⟩ := ginibreBridgeStep_memLp_bounds ν
    (H[k].withDensity (ginibreSpectralHeatKernel k t)) ENNReal.ofReal_ne_top i
    (hStep ht n h₁ h₂ i) f hMem hNorm
  refine ⟨hLp,hU.trans ?_⟩
  rw [show (1/(6:ℝ≥0∞)).toReal=(1/6:ℝ) by norm_num [ENNReal.toReal_div],
    ENNReal.ofReal_rpow_of_nonneg hD.le (by norm_num),← ENNReal.ofReal_mul (Real.rpow_nonneg hD.le _)]
  apply ENNReal.ofReal_le_ofReal
  have hPow : D^(1/6:ℝ)≤max 1 D :=
    (Real.rpow_le_rpow hD.le (le_max_right 1 D) (by norm_num)).trans
      (Real.rpow_le_self_of_one_le (le_max_left 1 D) (by norm_num))
  exact (mul_le_mul_of_nonneg_right hPow (mul_nonneg hA.le (Real.sqrt_nonneg _))).trans_eq (by dsimp only [B]; ring)

end NHBandPoisson
