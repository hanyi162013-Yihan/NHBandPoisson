module

public import NHBandPoisson.CrossoverCompactBridgeMarginalLimit
public import NHBandPoisson.GinibreSpectralBridgeWindowMoments

/-! The compact bridge increment moments extend to total times in a
compact subinterval of the positive axis by bounding its return density. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

theorem exists_crossoverCompactBridgeMarginalDensity_le (k : ℕ)
    {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    ∃ C>0,∀ {s r : ℝ}, 0<s → a≤r → s+r≤b → ∀ u : G[k],
      crossoverCompactBridgeMarginalDensity k s r u≤
        ENNReal.ofReal C*ginibreSpectralHeatKernel k s u := by
  let h (t : ℝ) := ginibreUnitaryHeatReal k t (1:G[k])
  have hCont : ContinuousOn h (Icc a b) := by
    intro t ht
    have hd := continuousAt_ginibreUnitaryHeatReal_joint k (t,(1:G[k])) (ha.trans_le ht.1)
    have hArg : ContinuousAt (fun t : ℝ ↦ (t,(1:G[k]))) t :=
      (continuous_id.prodMk continuous_const).continuousAt
    exact (hd.comp (f:=fun s : ℝ ↦ (s,(1:G[k]))) hArg).continuousWithinAt
  obtain ⟨lo,hlo,hMin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hCont
  obtain ⟨hi,hhi,hMax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hCont
  have hPos (t : ℝ) (ht : t ∈ Icc a b) : 0<h t :=
    ENNReal.ofReal_pos.mp (ginibreSpectralHeatKernel_one_pos (k:=k) t (ha.trans_le ht.1))
  refine ⟨h hi/h lo,div_pos (hPos hi hhi) (hPos lo hlo),?_⟩
  intro s r hs hr hTime u
  have hrI : r∈Icc a b := ⟨hr,by linarith⟩
  have htI : s+r∈Icc a b := ⟨by linarith,hTime⟩
  have hRatio : h r/h (s+r) ≤ h hi/h lo :=
    div_le_div₀ (hPos hi hhi).le (hMax hrI) (hPos lo hlo) (hMin htI)
  let p := ginibreSpectralHeatKernel k
  have hPeak : p r u⁻¹≤p r 1 :=
    ginibreUnitaryKernelConvolutionSemigroup_le_at_one k p (measurable_ginibreSpectralHeatKernel k)
      (ginibreKernelConvolutionSemigroup_spectralHeat k) ginibreSpectralHeatKernel_inv
      (fun t _ v ↦ ginibreSpectralHeatKernel_ne_top k t v) (ha.trans_le hr) u⁻¹
  have hBound : (p (s+r) 1)⁻¹*p r 1≤ENNReal.ofReal (h hi/h lo) := by
    have h' := ENNReal.ofReal_le_ofReal hRatio
    rw [ENNReal.ofReal_div_of_pos (hPos (s+r) htI),div_eq_mul_inv,mul_comm] at h'
    exact h'
  calc
    _ = ((p (s+r) 1)⁻¹*p r u⁻¹)*p s u := by
      unfold crossoverCompactBridgeMarginalDensity p
      ac_rfl
    _ ≤ ((p (s+r) 1)⁻¹*p r 1)*p s u := mul_le_mul' (mul_le_mul' le_rfl hPeak) le_rfl
    _ ≤ _ := mul_le_mul' hBound le_rfl

set_option maxHeartbeats 5300000 in
theorem exists_lintegral_crossoverCompactBridgeMarginal_energy_pow_le (k : ℕ) (hk : 0<k)
    {a b : ℝ} (ha : 0<a) (hab : a≤b) (j : ℕ) :
    ∃ C>0,∀ {s r : ℝ}, 0<s → a≤r → s+r≤b →
      (∫⁻ u,ENNReal.ofReal ((ginibreAngularStepEnergy u)^j)
        ∂H[k].withDensity (crossoverCompactBridgeMarginalDensity k s r))≤ENNReal.ofReal (C*s^j) := by
  obtain ⟨s₀,α,A,hs₀,hα,hA,Hstep⟩ := exists_ginibreSpectralHeatStep_exponentialEnergy_le k hk
  obtain ⟨B,hB,Hdensity⟩ := exists_crossoverCompactBridgeMarginalDensity_le k ha hab
  obtain ⟨u₀,_,hMax⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α:=G[k]))
    (continuous_ginibreAngularStepEnergy (k:=k)).continuousOn
  let E := ginibreAngularStepEnergy (k:=k)
  let F (u : G[k]) := ENNReal.ofReal ((E u)^j)
  have hF : Measurable F := (measurable_ginibreAngularStepEnergy.pow_const _).ennreal_ofReal
  let C₁ := B*((j.factorial:ℝ)/α^j)*A
  let C₂ := (E u₀/s₀)^j
  refine ⟨C₁+C₂,add_pos_of_pos_of_nonneg (by unfold C₁; positivity)
    (by unfold C₂; exact pow_nonneg (div_nonneg (ginibreAngularStepEnergy_nonneg _) hs₀.le) _),?_⟩
  intro s r hs hr hTime
  let ρ := H[k].withDensity (crossoverCompactBridgeMarginalDensity k s r)
  let p := ginibreSpectralHeatKernel k
  let ν := H[k].withDensity (p s)
  have hC₂ : 0≤C₂ := pow_nonneg (div_nonneg (ginibreAngularStepEnergy_nonneg _) hs₀.le) _
  have hC₁ : 0≤C₁ := by unfold C₁; positivity
  by_cases hSmall : s≤s₀
  · let L := (j.factorial:ℝ)*(s/α)^j
    let G (u : G[k]) := ENNReal.ofReal (Real.exp (α*E u/s))
    have hL : 0≤L := by unfold L; positivity
    have hG : Measurable G :=
      ((measurable_ginibreAngularStepEnergy.const_mul α).div_const s).exp.ennreal_ofReal
    have hp : (∫⁻ u,F u ∂ν)≤ENNReal.ofReal (L*A) := by
      calc
        _ ≤ ∫⁻ u,ENNReal.ofReal L*G u ∂ν := lintegral_mono fun u ↦ by
          rw [← ENNReal.ofReal_mul hL]
          exact ENNReal.ofReal_le_ofReal (ginibre_energy_pow_le_exp hs hα (ginibreAngularStepEnergy_nonneg _) j)
        _ ≤ _ := by
          rw [lintegral_const_mul _ hG,ENNReal.ofReal_mul hL]
          exact mul_le_mul' le_rfl (Hstep s hs hSmall)
    calc
      _ ≤ ∫⁻ u,ENNReal.ofReal B*(p s u*F u) ∂H[k] := by
        rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_crossoverCompactBridgeMarginalDensity k s r) hF]
        refine lintegral_mono fun u ↦ ?_
        rw [← mul_assoc]
        exact mul_le_mul' (Hdensity hs hr hTime u) le_rfl
      _ = ENNReal.ofReal B*(∫⁻ u,F u ∂ν) := by
        have hP : Measurable (fun u ↦ p s u*F u) := (measurable_ginibreSpectralHeatKernel k s).mul hF
        rw [lintegral_const_mul _ hP]
        apply congrArg (ENNReal.ofReal B * ·)
        exact (lintegral_withDensity_eq_lintegral_mul _ (measurable_ginibreSpectralHeatKernel k s) hF).symm
      _ ≤ ENNReal.ofReal (C₁*s^j) := by
        refine (mul_le_mul' (b:=ENNReal.ofReal B) le_rfl hp).trans_eq ?_
        rw [← ENNReal.ofReal_mul hB.le]
        congr 1
        unfold C₁ L
        rw [div_pow]
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hC₂) (pow_nonneg hs.le _))
  · let _ : IsProbabilityMeasure ρ := ⟨by
      unfold ρ
      rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
      exact lintegral_crossoverCompactBridgeMarginalDensity k hs (ha.trans_le hr)⟩
    have hPoint (u : G[k]) : E u≤(E u₀/s₀)*s := calc
      _ ≤ E u₀ := hMax (Set.mem_univ u)
      _ = (E u₀/s₀)*s₀ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_ge hSmall)
        (div_nonneg (ginibreAngularStepEnergy_nonneg _) hs₀.le)
    calc
      _ ≤ ∫⁻ _ : G[k],ENNReal.ofReal (C₂*s^j) ∂ρ := lintegral_mono fun u ↦ by
        unfold C₂
        rw [← mul_pow]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (ginibreAngularStepEnergy_nonneg _) (hPoint u) _)
      _ = ENNReal.ofReal (C₂*s^j) := by simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hC₁) (pow_nonneg hs.le _))

end NHBandPoisson
