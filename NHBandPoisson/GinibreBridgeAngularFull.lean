module

public import NHBandPoisson.GinibreLinearAngularPhase
public import NHBandPoisson.GinibreBridgeOneStep

/-! The short-window variance and the geometric truncation tail give
the full cyclic cubic bound under the closed bridge. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 2400000 in
theorem memLp_and_integral_sq_ginibreBridgeAngularFull_le
    (k L : ℕ) [NeZero L] (hL : 0 < L)
    (p : ℝ → G[k] → ℝ≥0∞) (hMeas : ∀ t : ℝ, Measurable (p t))
    (hSG : ginibreKernelConvolutionSemigroup (complexUnitaryHaar (Fin k)) p)
    (hSym : ∀ t>0, ∀ a, p t a⁻¹=p t a) (hFinite : ∀ t>0, ∀ a, p t a≠⊤)
    {τ q c C : ℝ} (hτ : 0<τ) (hq : 0≤q) (hc : 0<c) (hC : 0≤C)
    (hUpper : ∀ j : ℕ, 0 < j → j ≤ L → (p ((j:ℝ)*τ) 1).toReal ≤ C/(((j:ℝ)*τ)^q))
    (hLower : c/(((L:ℝ)*τ)^q) ≤ (p ((L:ℝ)*τ) 1).toReal)
    (ζ : G[k] → M[k]) (hζ : Measurable ζ)
    (hProb : IsProbabilityMeasure ((complexUnitaryHaar (Fin k)).withDensity (p τ)))
    {v a r : ℝ} (hv : 0≤v) (ha : |a|≤r) (hhalf : 1/2≤r) (hr : r<1) :
    let η := (complexUnitaryHaar (Fin k)).withDensity (p τ)
    let ρ := η.map ζ
    MeasurePreserving (fun z : M[k] ↦ -z) ρ ρ →
    MemLp id 6 ρ → eLpNorm id 6 ρ≤ENNReal.ofReal v →
    ∀ hCast : (L-1)+1=L,
    let ν := ginibreNormalizedClosedBridge (complexUnitaryHaar (Fin k)) p τ (L-1)
    let z (i : Fin L) (x : Fin ((L-1)+1) → G[k]) := ζ (x (Fin.cast hCast.symm i))
    let F (x : Fin ((L-1)+1) → G[k]) :=
      ∑ i : Fin L, ginibreCyclicAngularCubic a L (fun j ↦ z j x) i
    (∀ i, MemLp (z i) 6 ν) → (∀ i, eLpNorm (z i) 6 ν ≤ ENNReal.ofReal v) →
    MemLp F 2 ν ∧ (∫ x, (F x)^2 ∂ν) ≤
      (256*((C/c)*3^q)*(1-r)⁻¹+32*((1-r)⁻¹)^2+8)*(L:ℝ)*(192*(k:ℝ)*(v/(1-r))^3)^2 := by
  intro η ρ hNeg hMom hNorm hCast ν z F hz hZ
  let D := (C/c)*3^q
  let A := 128*D*(1-r)⁻¹
  have hA : 0 ≤ A := by unfold A D; positivity
  have h := memLp_and_integral_sq_ginibreCyclicAngularCubic_le hL z hz hA hv hZ ha hr
  have hLarge (h : 8 ≤ L) := memLp_and_integral_sq_ginibreBridgeAngularTruncated_le k L h p
    hMeas hSG hSym hFinite hτ hq hc hC hUpper hLower ζ hζ hProb hv ha hhalf hr hNeg hMom hNorm hCast
  refine (h (fun h₈ ↦ ⟨(hLarge h₈).1,(hLarge h₈).2.trans_eq ?_⟩)).imp_right ?_
  · unfold A D
    ring
  · intro hFull
    exact hFull.trans_eq (by unfold A D; ring)

set_option maxHeartbeats 1800000 in
theorem ginibreNormalizedBridge_log_sixth_bounds
    (k L : ℕ) (hL : 2 ≤ L)
    (p : ℝ → G[k] → ℝ≥0∞) (hMeas : ∀ t : ℝ, Measurable (p t))
    (hSG : ginibreKernelConvolutionSemigroup (complexUnitaryHaar (Fin k)) p)
    (hSym : ∀ t>0, ∀ a, p t a⁻¹=p t a) (hFinite : ∀ t>0, ∀ a, p t a≠⊤)
    {τ q c C : ℝ} (hτ : 0<τ) (hq : 0≤q) (hc : 0<c) (hC : 0≤C)
    (hUpper : ∀ j : ℕ, 0 < j → j ≤ L → (p ((j:ℝ)*τ) 1).toReal ≤ C/(((j:ℝ)*τ)^q))
    (hLower : c/(((L:ℝ)*τ)^q) ≤ (p ((L:ℝ)*τ) 1).toReal)
    (ζ : G[k] → M[k])
    {v : ℝ} (hv : 0 ≤ v) :
    let η := (complexUnitaryHaar (Fin k)).withDensity (p τ)
    IsProbabilityMeasure η → MemLp ζ 6 η → eLpNorm ζ 6 η ≤ ENNReal.ofReal v →
    ∀ hCast : (L-1)+1=L,
    let ν := ginibreNormalizedClosedBridge (complexUnitaryHaar (Fin k)) p τ (L-1)
    ∀ i : Fin L,
      let z (x : Fin ((L-1)+1) → G[k]) := ζ (x (Fin.cast hCast.symm i))
      MemLp z 6 ν ∧ eLpNorm z 6 ν ≤ ENNReal.ofReal (max 1 ((C/c)*3^q)*v) := by
  intro η hProb hMom hNorm hCast ν i z
  let D := (C/c)*3^q
  have hD : 0 ≤ D := by unfold D; positivity
  have hDom : ν.map (Function.eval (Fin.cast hCast.symm i)) ≤ ENNReal.ofReal D • η := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hL
    have hL' : L=1+n+1 := by omega
    clear hn
    subst L
    have hU := hUpper (n+1) (by omega) (by omega)
    rw [show ((n+1:ℕ):ℝ)=(n:ℝ)+1 from Nat.cast_succ _] at hU
    rw [show ((1+n+1:ℕ):ℝ)=((1+n:ℕ):ℝ)+1 from Nat.cast_succ _] at hLower
    exact map_ginibreNormalizedUnitaryBridge_step_le_of_peak k p hMeas hSG hSym hFinite
      hτ hq hc hC n hU hLower hProb _
  have h := ginibreBridgeStep_memLp_bounds ν η ENNReal.ofReal_ne_top _ hDom ζ hMom hNorm
  refine ⟨h.1,h.2.trans ?_⟩
  rw [show (1/(6:ℝ≥0∞)).toReal=(1/6:ℝ) by norm_num [ENNReal.toReal_div],
    ENNReal.ofReal_rpow_of_nonneg hD (by norm_num),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hD _)]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ hv
  exact (Real.rpow_le_rpow hD (le_max_right 1 D) (by norm_num)).trans
    (Real.rpow_le_self_of_one_le (le_max_left 1 D) (by norm_num))

end NHBandPoisson
