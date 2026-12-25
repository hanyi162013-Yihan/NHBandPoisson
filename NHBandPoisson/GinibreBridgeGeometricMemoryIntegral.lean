module

public import NHBandPoisson.GinibreGeometricMemoryMoments
public import NHBandPoisson.GinibreSpectralBridgeWindowMoments
public import NHBandPoisson.GinibreSpectralBridgeExit

/-! Geometric memory preserves uniform one-step moment estimates,
with its total geometric mass as the loss. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

theorem lintegral_ginibreGeometricMemory_le {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    {μ : Measure Ω} (p : I → I) {b : ℝ} (hb : 0≤b) (hb₁ : b<1)
    (f : I → Ω → ℝ) (hf : ∀ i, Measurable (f i)) (hf₀ : ∀ i x, 0≤f i x)
    {C : ℝ} (h : ∀ i, (∫⁻ x, ENNReal.ofReal (f i x) ∂μ)≤ENNReal.ofReal C) (i : I) :
    (∫⁻ x, ENNReal.ofReal (ginibreGeometricMemory p b (fun j ↦ f j x) i) ∂μ)≤
      ENNReal.ofReal ((1-b)⁻¹*C) := by
  let u (n : ℕ) (x : Ω) := ENNReal.ofReal (b^n)*ENNReal.ofReal (f (p^[n] i) x)
  have hu (n : ℕ) : Measurable (u n) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp (hf (p^[n] i)))
  have he (x : Ω) : ENNReal.ofReal (ginibreGeometricMemory p b (fun j ↦ f j x) i)=∑' n, u n x := by
    unfold ginibreGeometricMemory
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (pow_nonneg hb n) (hf₀ (p^[n] i) x))
      (summable_ginibreGeometricMemory p hb hb₁ (fun j ↦ f j x) (fun j ↦ hf₀ j x) i)]
    apply tsum_congr
    intro n
    exact ENNReal.ofReal_mul (pow_nonneg hb _)
  simp_rw [he]
  rw [lintegral_tsum (fun n ↦ (hu n).aemeasurable)]
  calc
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (b^n)*ENNReal.ofReal C := by
      apply ENNReal.tsum_le_tsum
      intro n
      unfold u
      have hf' : Measurable (fun x : Ω ↦ ENNReal.ofReal (f (p^[n] i) x)) :=
        ENNReal.measurable_ofReal.comp (hf (p^[n] i))
      rw [lintegral_const_mul _ hf']
      exact mul_le_mul' le_rfl (h (p^[n] i))
    _ = _ := by
      rw [ENNReal.tsum_mul_right,← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ pow_nonneg hb n)
        (summable_geometric_of_lt_one hb hb₁),tsum_geometric_of_lt_one hb hb₁,
        ENNReal.ofReal_mul (inv_nonneg.mpr (sub_nonneg.mpr hb₁.le))]

set_option maxHeartbeats 1800000 in
theorem lintegral_sq_ginibreAngularMemory_le {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    {μ : Measure Ω} (p : I → I) {b D C : ℝ} (hb : 0≤b) (hb₁ : b<1) (_hD : 0≤D)
    (x z : I → Ω → ℝ) (hx : ∀ i t, 0≤x i t) (hz : ∀ i t, 0≤z i t)
    (hZ : ∀ i, Measurable (z i))
    (hMem : ∀ i t, x i t≤D*ginibreGeometricMemory p b (fun j ↦ z j t) i)
    (hE : ∀ i, (∫⁻ t, ENNReal.ofReal ((z i t)^2) ∂μ)≤ENNReal.ofReal C)
    (i : I) :
    (∫⁻ t, ENNReal.ofReal ((x i t)^2) ∂μ)≤ENNReal.ofReal ((D/(1-b))^2*C) := by
  let K := D^2*(1-b)⁻¹
  let g (t : Ω) := ginibreGeometricMemory p b (fun j ↦ (z j t)^2) i
  have hK : 0≤K := by unfold K; positivity
  have hPt (t : Ω) : (x i t)^2≤K*g t := by
    calc
      _ ≤ (D*ginibreGeometricMemory p b (fun j ↦ z j t) i)^2 :=
        pow_le_pow_left₀ (hx i t) (hMem i t) _
      _ = D^2*(ginibreGeometricMemory p b (fun j ↦ z j t) i)^2 := mul_pow _ _ _
      _ ≤ D^2*((1-b)⁻¹*g t) := mul_le_mul_of_nonneg_left
        (sq_ginibreGeometricMemory_le p hb hb₁ _ (fun j ↦ hz j t) i) (sq_nonneg _)
      _ = _ := by unfold K; ring
  have hh := lintegral_ginibreGeometricMemory_le (μ:=μ) p hb hb₁
    (fun j t ↦ (z j t)^2) (fun j ↦ (hZ j).pow_const 2) (fun j t ↦ sq_nonneg (z j t)) hE i
  calc
    _ ≤ ∫⁻ t, ENNReal.ofReal K*ENNReal.ofReal (g t) ∂μ := lintegral_mono (fun t ↦ by
      rw [← ENNReal.ofReal_mul hK]
      exact ENNReal.ofReal_le_ofReal (hPt t))
    _ ≤ ENNReal.ofReal K*ENNReal.ofReal ((1-b)⁻¹*C) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul' le_rfl hh
    _ = _ := by
      rw [← ENNReal.ofReal_mul hK]
      congr 1
      unfold K
      ring

local notation "G[" j "]" => ComplexUnitary (Fin j)
local notation "H[" j "]" => complexUnitaryHaar (Fin j)

set_option maxHeartbeats 2000000 in
theorem exists_ginibreSpectralHeatBridge_step_energy_moments_le (k : ℕ) (hk : 0<k) :
    ∃ T : ℝ, 0<T ∧ ∀ j : ℕ, ∃ C : ℝ, 0<C ∧ ∀ t : ℝ, 0<t → ∀ l : ℕ, 1≤l →
      (l+1:ℝ)*t≤T → ∀ i : Fin (l+1),
      (∫⁻ x, ENNReal.ofReal ((ginibreAngularStepEnergy (x i))^j)
        ∂ginibreSpectralHeatBridge k t l) ≤ ENNReal.ofReal (C*t^j) := by
  obtain ⟨T₁,a,A,hT₁,ha,hA,hE⟩ := exists_ginibreSpectralHeatStep_exponentialEnergy_le k hk
  obtain ⟨T₂,B,hT₂,hB,hMarginal⟩ := exists_ginibreSpectralHeatBridge_step_bound k
  refine ⟨min T₁ T₂,lt_min hT₁ hT₂,fun j ↦ ?_⟩
  let C := (j.factorial:ℝ)*B*A/a^j
  have hj : 0<(j.factorial:ℝ) := by exact_mod_cast j.factorial_pos
  refine ⟨C,by unfold C; positivity,?_⟩
  intro t ht l hl hSmall i
  let μ := (H[k]).withDensity (ginibreSpectralHeatKernel k t)
  let ν := ginibreSpectralHeatBridge k t l
  let f (x : G[k]) := ENNReal.ofReal ((ginibreAngularStepEnergy x)^j)
  let g (x : G[k]) := ENNReal.ofReal (Real.exp (a*ginibreAngularStepEnergy x/t))
  let D := (j.factorial:ℝ)*(t/a)^j
  have hD : 0≤D := by unfold D; positivity
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (measurable_ginibreAngularStepEnergy.pow_const _)
  have hL : 1≤(l+1:ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg l)
  have htT : t≤T₁ := ((one_mul t).symm.le.trans (mul_le_mul_of_nonneg_right hL ht.le)).trans
    (hSmall.trans (min_le_left _ _))
  have hStep : (∫⁻ u, f u ∂μ)≤ENNReal.ofReal (D*A) := by
    have hh (u : G[k]) : f u≤ENNReal.ofReal D*g u := by
      change ENNReal.ofReal ((ginibreAngularStepEnergy u)^j)≤
        ENNReal.ofReal D*ENNReal.ofReal (Real.exp (a*ginibreAngularStepEnergy u/t))
      rw [← ENNReal.ofReal_mul hD]
      exact ENNReal.ofReal_le_ofReal (ginibre_energy_pow_le_exp ht ha (ginibreAngularStepEnergy_nonneg u) j)
    refine (lintegral_mono hh).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul hD]
    exact mul_le_mul' le_rfl (hE t ht htT)
  change (∫⁻ x, f (x i) ∂ν)≤_
  have hEval : Measurable (Function.eval i : (Fin (l+1) → G[k]) → G[k]) := measurable_pi_apply i
  rw [← show (∫⁻ u, f u ∂ν.map (Function.eval i))=∫⁻ x, f (x i) ∂ν from lintegral_map hf hEval]
  calc
    _ ≤ ∫⁻ u, f u ∂ENNReal.ofReal B • μ := lintegral_mono'
      (hMarginal t ht l hl (hSmall.trans (min_le_right _ _)) i) le_rfl
    _ ≤ ENNReal.ofReal B*ENNReal.ofReal (D*A) := by
      rw [lintegral_smul_measure,smul_eq_mul]
      exact mul_le_mul' le_rfl hStep
    _ = _ := by
      rw [← ENNReal.ofReal_mul hB.le]
      congr 1
      unfold D C
      rw [div_pow]
      ring

end NHBandPoisson
