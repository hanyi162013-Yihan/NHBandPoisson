module

public import NHBandPoisson.GinibreSpectralBridgeIntervalMoments
public import NHBandPoisson.GinibreDyadicMomentScale
public import NHBandPoisson.GinibreUnitaryChordalDistance
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! A maximum over all heat-bridge prefixes has fixed-order moments
on the square-root total-time scale. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)

theorem measurable_ginibreUnitaryChordalLength {k : ℕ} :
    Measurable (ginibreUnitaryChordalLength (k:=k)) :=
  Real.continuous_sqrt.measurable.comp measurable_ginibreAngularStepEnergy

private theorem ginibreUnitaryChordalLength_one {k : ℕ} :
    ginibreUnitaryChordalLength (1:G[k])=0 := by
  simp [ginibreUnitaryChordalLength,ginibreAngularStepEnergy,ginibreHilbertSchmidtSq_eq_sum]

theorem measurable_ginibreDyadicHeatMaximum (k L d b : ℕ) :
    Measurable (fun x : Fin L → G[k] ↦ ginibreDyadicGroupMaximum ginibreUnitaryChordalLength x d b) := by
  let f (i : ℕ) (x : Fin L → G[k]) := ginibreUnitaryChordalLength
    (ginibreGroupIntervalProduct x (i*2^b) ((i+1)*2^b))
  have hs : (Finset.range (2^(d-b))).Nonempty :=
    ⟨0,Finset.mem_range.mpr (Nat.pow_pos (by decide))⟩
  have h := Finset.measurable_sup' (f:=f) hs (fun i _ ↦ measurable_ginibreUnitaryChordalLength.comp
    (measurable_ginibreGroupIntervalProduct L (i*2^b) ((i+1)*2^b)))
  convert h using 1
  funext x
  exact (Finset.sup'_apply hs f x).symm

theorem ginibre_eLpNorm_le_of_integral_power {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (f : Ω → ℝ) (hf : Measurable f) (h₀ : ∀ x, 0≤f x)
    {p : ℕ} (hp : 0<p) {D : ℝ} (hD : 0≤D)
    (h : (∫⁻ x, ENNReal.ofReal ((f x)^p) ∂ν)≤ENNReal.ofReal D) :
    eLpNorm f (p:ℝ≥0∞) ν≤ENNReal.ofReal (D^(1/(p:ℝ))) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by exact_mod_cast hp.ne') (ENNReal.natCast_ne_top p)
    hf.aestronglyMeasurable,ENNReal.toReal_natCast]
  simp_rw [ENNReal.rpow_natCast,← ofReal_norm,Real.norm_of_nonneg (h₀ _),← ENNReal.ofReal_pow (h₀ _)]
  rw [← ENNReal.ofReal_rpow_of_nonneg hD (by positivity)]
  exact ENNReal.rpow_le_rpow h (by positivity)

set_option maxHeartbeats 4000000 in
theorem lintegral_ginibreDyadicHeatMaximum_pow_le_of_length (k l d b j : ℕ)
    {τ C : ℝ} (hτ : 0<τ) (hC : 0<C) (hj : 0<j)
    (hInt : ∀ a e : ℕ, a≤e → e≤l+1 → e-a=2^b →
      (∫⁻ x : Fin (l+1) → G[k], ENNReal.ofReal
          ((ginibreAngularStepEnergy (ginibreGroupIntervalProduct x a e))^j)
          ∂ginibreSpectralHeatBridge k τ l)≤ENNReal.ofReal (C*((↑(e-a):ℝ)*τ)^j)) :
    (∫⁻ x : Fin (l+1) → G[k], ENNReal.ofReal
      ((ginibreDyadicGroupMaximum ginibreUnitaryChordalLength x d b)^(2*j))
        ∂ginibreSpectralHeatBridge k τ l)≤
      ENNReal.ofReal (C*(2:ℝ)^(d-b)*((2:ℝ)^b*τ)^j) := by
  let ν := ginibreSpectralHeatBridge k τ l
  let s := Finset.range (2^(d-b))
  let f (i : ℕ) (x : Fin (l+1) → G[k]) :=
    ginibreUnitaryChordalLength (ginibreGroupIntervalProduct x (i*2^b) ((i+1)*2^b))
  let N (x : Fin (l+1) → G[k]) := ginibreDyadicGroupMaximum ginibreUnitaryChordalLength x d b
  let E (i : ℕ) (x : Fin (l+1) → G[k]) := ENNReal.ofReal ((f i x)^(2*j))
  have hs : s.Nonempty := ⟨0,Finset.mem_range.mpr (Nat.pow_pos (by decide))⟩
  have hMeas (i : ℕ) : Measurable (E i) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_ginibreUnitaryChordalLength.comp
        (measurable_ginibreGroupIntervalProduct (l+1) (i*2^b) ((i+1)*2^b))).pow_const _)
  have hPt (x : Fin (l+1) → G[k]) :
      ENNReal.ofReal ((N x)^(2*j))≤∑ i∈s, E i x := by
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ f i x)
    change N x=f i x at he
    rw [he]
    exact Finset.single_le_sum (fun _ _ ↦ zero_le : ∀ i∈s, 0≤E i x) hi
  have hOne (i : ℕ) : (∫⁻ x, E i x ∂ν)≤ENNReal.ofReal (C*((2:ℝ)^b*τ)^j) := by
    by_cases hi : (i+1)*2^b≤l+1
    · have hc : (i+1)*2^b-i*2^b=2^b := by rw [Nat.add_mul,one_mul,Nat.add_sub_cancel_left]
      have h := hInt (i*2^b) ((i+1)*2^b) (Nat.mul_le_mul_right _ (Nat.le_succ _)) hi hc
      rw [hc,Nat.cast_pow,Nat.cast_ofNat] at h
      unfold E f ginibreUnitaryChordalLength
      simp_rw [pow_mul,Real.sq_sqrt (ginibreAngularStepEnergy_nonneg _)]
      exact h
    · have hZ (x : Fin (l+1) → G[k]) : E i x=0 := by
        unfold E f ginibreGroupIntervalProduct
        rw [dite_eq_right hi,ginibreUnitaryChordalLength_one,zero_pow (by omega),ENNReal.ofReal_zero]
      simp_rw [hZ,lintegral_zero]
      exact zero_le
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_finsetSum s (fun i _ ↦ hMeas i)]
  calc
    _ ≤ ∑ _ ∈ s, ENNReal.ofReal (C*((2:ℝ)^b*τ)^j) := Finset.sum_le_sum fun i _ ↦ hOne i
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),Finset.sum_const,nsmul_eq_mul]
      congr 1
      simp only [s,Finset.card_range,Nat.cast_pow,Nat.cast_ofNat]
      ring

set_option maxHeartbeats 4200000 in
theorem eLpNorm_ginibreDyadicHeatMaximum_le_of_length (k l d b j : ℕ)
    {τ C : ℝ} (hτ : 0<τ) (hC : 0<C) (hj : 2≤j)
    (hInt : ∀ a e : ℕ, a≤e → e≤l+1 → e-a=2^b →
      (∫⁻ x : Fin (l+1) → G[k], ENNReal.ofReal
          ((ginibreAngularStepEnergy (ginibreGroupIntervalProduct x a e))^j)
          ∂ginibreSpectralHeatBridge k τ l)≤ENNReal.ofReal (C*((↑(e-a):ℝ)*τ)^j)) :
    eLpNorm (fun x : Fin (l+1) → G[k] ↦ ginibreDyadicGroupMaximum ginibreUnitaryChordalLength x d b)
      ((2*j:ℕ):ℝ≥0∞) (ginibreSpectralHeatBridge k τ l)≤
      ENNReal.ofReal (C^(1/(2*(j:ℝ)))*(((2:ℝ)^(d-b))^(1/4:ℝ)*Real.sqrt ((2:ℝ)^b))*Real.sqrt τ) := by
  let p := 2*j
  let ν := ginibreSpectralHeatBridge k τ l
  let M (x : Fin (l+1) → G[k]) := ginibreDyadicGroupMaximum ginibreUnitaryChordalLength x d b
  have hm (x : Fin (l+1) → G[k]) : 0≤M x :=
    ginibreDyadicGroupMaximum_nonneg _ ginibreUnitaryChordalLength_nonneg x d b
  have hJ : 0<(j:ℝ) := by exact_mod_cast (show 0<j by omega)
  have hjR : (2:ℝ)≤j := by exact_mod_cast hj
  have h₄ : (4:ℝ)≤2*(j:ℝ) := by linarith only [hjR]
  have hRoot : 1/(2*(j:ℝ))≤1/4 := one_div_le_one_div_of_le (by norm_num) h₄
  have hBound := lintegral_ginibreDyadicHeatMaximum_pow_le_of_length k l d b j hτ hC (by omega) hInt
  refine (ginibre_eLpNorm_le_of_integral_power ν M (measurable_ginibreDyadicHeatMaximum _ _ _ _) hm
    (p:=p) (by unfold p; omega) (by positivity) hBound).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [show (p:ℝ)=2*(j:ℝ) by simp [p]]
  rw [Real.mul_rpow (by positivity : 0≤C*(2:ℝ)^(d-b)) (by positivity),
    Real.mul_rpow hC.le (by positivity),
    ← Real.rpow_natCast_mul (x:=(2:ℝ)^b*τ) (by positivity),
    show (j:ℝ)*(1/(2*(j:ℝ)))=1/2 by field_simp,
    ← Real.sqrt_eq_rpow,Real.sqrt_mul (by positivity)]
  have hCount : (1:ℝ)≤(2:ℝ)^(d-b) := one_le_pow₀ (by norm_num)
  have hR := Real.rpow_le_rpow_of_exponent_le hCount hRoot
  calc
    _ ≤ (C^(1/(2*(j:ℝ)))*(((2:ℝ)^(d-b))^(1/4:ℝ)))*(Real.sqrt ((2:ℝ)^b)*Real.sqrt τ) := by gcongr
    _ = _ := by ring

theorem lintegral_ginibreDyadicHeatMaximum_pow_le (k l d b j : ℕ)
    {τ C : ℝ} (hτ : 0<τ) (hC : 0<C) (hj : 0<j)
    (hInt : ∀ a b : ℕ, a≤b → b≤l+1 →
      (∫⁻ x : Fin (l+1) → G[k], ENNReal.ofReal
          ((ginibreAngularStepEnergy (ginibreGroupIntervalProduct x a b))^j)
          ∂ginibreSpectralHeatBridge k τ l)≤ENNReal.ofReal (C*((↑(b-a):ℝ)*τ)^j)) :
    (∫⁻ x : Fin (l+1) → G[k], ENNReal.ofReal
      ((ginibreDyadicGroupMaximum ginibreUnitaryChordalLength x d b)^(2*j))
        ∂ginibreSpectralHeatBridge k τ l)≤
      ENNReal.ofReal (C*(2:ℝ)^(d-b)*((2:ℝ)^b*τ)^j) :=
  lintegral_ginibreDyadicHeatMaximum_pow_le_of_length k l d b j hτ hC hj
    (fun a e hae he _ ↦ hInt a e hae he)

theorem eLpNorm_ginibreDyadicHeatMaximum_le (k l d b j : ℕ)
    {τ C : ℝ} (hτ : 0<τ) (hC : 0<C) (hj : 2≤j)
    (hInt : ∀ a b : ℕ, a≤b → b≤l+1 →
      (∫⁻ x : Fin (l+1) → G[k], ENNReal.ofReal
          ((ginibreAngularStepEnergy (ginibreGroupIntervalProduct x a b))^j)
          ∂ginibreSpectralHeatBridge k τ l)≤ENNReal.ofReal (C*((↑(b-a):ℝ)*τ)^j)) :
    eLpNorm (fun x : Fin (l+1) → G[k] ↦ ginibreDyadicGroupMaximum ginibreUnitaryChordalLength x d b)
      ((2*j:ℕ):ℝ≥0∞) (ginibreSpectralHeatBridge k τ l)≤
      ENNReal.ofReal (C^(1/(2*(j:ℝ)))*(((2:ℝ)^(d-b))^(1/4:ℝ)*Real.sqrt ((2:ℝ)^b))*Real.sqrt τ) :=
  eLpNorm_ginibreDyadicHeatMaximum_le_of_length k l d b j hτ hC hj
    (fun a e hae he _ ↦ hInt a e hae he)

end NHBandPoisson
