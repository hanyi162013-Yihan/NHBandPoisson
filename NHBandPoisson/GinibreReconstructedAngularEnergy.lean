module

public import NHBandPoisson.GinibreMatrixHeatEnergy
public import NHBandPoisson.GinibreGeometricMemoryMoments
public import NHBandPoisson.GinibreSpectralBridgeEnergyMoments

/-! The nonlinear angular increment energy is controlled by the positive
heat-bridge energy on the same sample path. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Operator BigOperators ENNReal

namespace NHBandPoisson

variable {k L : ℕ}
local notation "J" => Fin L
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => ComplexUnitary (Fin k)

theorem sum_norm_sq_ginibreReconstructedAngular_le (hk : 0<k) (prev : J ≃ J)
    {b D ε : ℝ} (hb : 0≤b) (hb' : b<1) (hD : 0≤D)
    (Y : J → U) (ζ : U → M) (ξ : J → M)
    (hζ : ∀ u, (ζ u).IsHermitian ∧ ‖ζ u‖≤Real.pi/(k:ℝ))
    (hExp : ∀ u, ginibreAngularStepEnergy u<ε → ginibreMatrixExponential (Complex.I • ζ u)=u.val)
    (hZero : ∀ u, ε≤ginibreAngularStepEnergy u → ζ u=0)
    (hMem : ∀ i, ‖ξ i‖≤D*ginibreGeometricMemory prev b (fun j ↦ ‖ζ (Y j)‖) i) :
    (∑ i, (ginibreMatrixOperatorNorm (ξ i))^2)≤
      ((D/(1-b))*((k:ℝ)*(Real.pi/2)))^2*ginibreTotalStepEnergy Y := by
  let m := (k:ℝ)*(Real.pi/2)
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have hm : 0≤m := by unfold m; positivity
  have hLog (u : U) : ‖ζ u‖≤m*Real.sqrt (ginibreAngularStepEnergy u) := by
    by_cases hu : ginibreAngularStepEnergy u<ε
    · have hHS : ginibreHilbertSchmidtSq (ζ u)≤Real.pi^2 := by
        refine (ginibreHilbertSchmidtSq_le_operator (ζ u)).trans ?_
        calc
          _ ≤ (k:ℝ)^2*(Real.pi/(k:ℝ))^2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hζ u).2 2) (sq_nonneg _)
          _ = _ := by rw [← mul_pow,mul_div_cancel₀ _ hk'.ne']
      exact norm_ginibreHermitian_le_sqrt_angularStepEnergy (ζ u) (hζ u).1 u (hExp u hu).symm hHS
    · rw [hZero u (le_of_not_gt hu),norm_zero]
      exact mul_nonneg hm (Real.sqrt_nonneg _)
  have hS := (sum_pow_ginibreGeometricMemory_bounds prev hb hb' hD
    (fun i ↦ ‖ξ i‖) (fun i ↦ ‖ζ (Y i)‖) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hMem).1
  change (∑ i, ‖ξ i‖^2)≤_
  refine hS.trans ((mul_le_mul_of_nonneg_left (?_: (∑ i, ‖ζ (Y i)‖^2)≤m^2*ginibreTotalStepEnergy Y)
    (sq_nonneg _)).trans_eq ?_)
  · unfold ginibreTotalStepEnergy
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h := pow_le_pow_left₀ (norm_nonneg _) (hLog (Y i)) 2
    rwa [mul_pow,Real.sq_sqrt (ginibreAngularStepEnergy_nonneg _)] at h
  · unfold m
    ring

set_option maxHeartbeats 2500000 in
theorem exists_ginibreSpectralHeatBridge_dominatedEnergy_moments (k : ℕ) (hk : 0<k)
    {D A : ℝ} (hD : 0<D) (hA : 0≤A) :
    ∃ T c C : ℝ, 0<T ∧ 0<c ∧ 0<C ∧ ∀ τ : ℝ, 0<τ → ∀ l : ℕ, 1≤l → (l+1:ℝ)*τ≤T →
      ∀ F : (Fin (l+1) → ComplexUnitary (Fin k)) → ℝ,
        (∀ x, 0≤F x ∧ F x≤D*ginibreTotalStepEnergy x) →
        let ν := ginibreSpectralHeatBridge k τ l
        (∫⁻ x, ENNReal.ofReal (Real.exp (A*F x)) ∂ν)≤ENNReal.ofReal C ∧
        ∀ p : ℕ, (∫⁻ x, ENNReal.ofReal ((F x)^p) ∂ν)≤
          ENNReal.ofReal ((p.factorial:ℝ)*c^p*C*(((l+1:ℝ)*τ)^p)) := by
  obtain ⟨T,a,C,hT,ha,hC,hExp⟩ := exists_ginibreSpectralHeatBridge_total_energy_exponential_le k hk
  let b := a/D
  have hb : 0<b := div_pos ha hD
  refine ⟨min T (b/(1+A)),b⁻¹,C,lt_min hT (by positivity),inv_pos.mpr hb,hC,?_⟩
  intro τ hτ l hl hτT F hF ν
  let t := (l+1:ℝ)*τ
  have ht : 0<t := by unfold t; positivity
  have hT' : t≤b/(1+A) := hτT.trans (min_le_right _ _)
  have hAE : A≤b/t := by
    apply (le_div_iff₀ ht).mpr
    have h := (le_div_iff₀ (by positivity : 0<1+A)).mp hT'
    nlinarith only [h,ht]
  have h := hExp τ hτ l hl (hτT.trans (min_le_left _ _))
  change (∫⁻ x, ENNReal.ofReal (Real.exp (a*ginibreTotalStepEnergy x/t)) ∂ν)≤_ at h
  have hDom (x : Fin (l+1) → ComplexUnitary (Fin k)) : b*F x/t≤a*ginibreTotalStepEnergy x/t := by
    apply div_le_div_of_nonneg_right _ ht.le
    refine (mul_le_mul_of_nonneg_left (hF x).2 hb.le).trans_eq ?_
    unfold b
    rw [← mul_assoc,div_mul_cancel₀ _ hD.ne']
  refine ⟨(lintegral_mono ?_).trans h,fun p ↦ ?_⟩
  · intro x
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hh := (mul_le_mul_of_nonneg_right hAE (hF x).1)
    exact (hh.trans_eq (by ring)).trans (hDom x)
  · let B := (p.factorial:ℝ)*(t/b)^p
    have hB : 0≤B := by unfold B; positivity
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal B*ENNReal.ofReal (Real.exp (a*ginibreTotalStepEnergy x/t)) ∂ν := by
        apply lintegral_mono
        intro x
        change ENNReal.ofReal ((F x)^p)≤ENNReal.ofReal B*ENNReal.ofReal (Real.exp (a*ginibreTotalStepEnergy x/t))
        rw [← ENNReal.ofReal_mul hB]
        exact ENNReal.ofReal_le_ofReal ((ginibre_energy_pow_le_exp ht hb (hF x).1 p).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hDom x)) hB))
      _ ≤ ENNReal.ofReal B*ENNReal.ofReal C := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul' le_rfl h
      _ = _ := by
        rw [← ENNReal.ofReal_mul hB]
        congr 1
        unfold B
        rw [div_eq_mul_inv,mul_pow]
        ring

end NHBandPoisson
