module

public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyConcentration

/-! Uniform error in exceedance probabilities for the finite
Gaussian approximation of the count-normalized bridge energy. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ProbabilityTheory

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 10000000 in
theorem exists_uniform_poissonCountNormalizedSwitchBridgeEnergy_truncation_le :
    ∃ D > (0:ℝ), ∀ (N : ℕ), 0 < N → ∀ (x : ℝ),
      let Q := (poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ)
      let QN := (poissonCountNormalizedSwitchBridgeEnergyTruncatedLaw N:Measure ℝ)
      0 ≤ Q.real (Ioi x)-QN.real (Ioi x) ∧
        Q.real (Ioi x)-QN.real (Ioi x) ≤ D/(N:ℝ)^(1/3:ℝ) := by
  obtain ⟨C,hC,hConc⟩ := exists_measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Ioc_le
  let K := (4/Real.pi)⁻¹*poissonSwitchVarianceRate/Real.pi^2
  have hK : 0 < K := div_pos
    (mul_pos (inv_pos.mpr (div_pos (by norm_num) Real.pi_pos)) poissonSwitchVarianceRate_pos)
    (pow_pos Real.pi_pos 2)
  refine ⟨C+K,add_pos hC hK,?_⟩
  intro N hN x Q QN
  let r := (N:ℝ)^(1/3:ℝ)
  have hN₀ : 0 < (N:ℝ) := by exact_mod_cast hN
  have hr : 0 < r := Real.rpow_pos_of_pos hN₀ _
  have hCube : r^3 = (N:ℝ) := by
    unfold r
    rw [← Real.rpow_natCast,← Real.rpow_mul hN₀.le]
    norm_num
  let δ := (r^2)⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  have hSqrt : Real.sqrt δ = r⁻¹ := by
    rw [show δ = (r^2)⁻¹ from rfl,Real.sqrt_inv,Real.sqrt_sq hr.le]
  have hNδ : (N:ℝ)*δ = r := by
    rw [← hCube,show δ = (r^2)⁻¹ from rfl]
    field_simp [hr.ne']
  have hUnion : Ioi x = Ioc x (x+δ) ∪ Ioi (x+δ) := by
    ext t
    change x < t ↔ (x < t ∧ t ≤ x+δ) ∨ x+δ < t
    constructor
    · intro ht
      rcases le_or_gt t (x+δ) with ht' | ht'
      · exact Or.inl ⟨ht,ht'⟩
      · exact Or.inr ht'
    · rintro (⟨ht,_⟩ | ht)
      · exact ht
      · linarith
  have hQ : Q.real (Ioi x) ≤ Q.real (Ioc x (x+δ))+Q.real (Ioi (x+δ)) :=
    calc
      _ = Q.real (Ioc x (x+δ) ∪ Ioi (x+δ)) := congrArg Q.real hUnion
      _ ≤ _ := measureReal_union_le _ _
  have hTail := (measureReal_poissonCountNormalizedSwitchBridgeEnergy_truncation_bracket hN (x+δ) hδ).2
  rw [add_sub_cancel_right] at hTail
  have hBracket : Q.real (Ioi (x+δ)) ≤ QN.real (Ioi x)+K/r := by
    convert hTail using 2
    calc
      K/r = K/((N:ℝ)*δ) := by rw [hNδ]
      _ = ((4/Real.pi)⁻¹*(poissonSwitchVarianceRate/(Real.pi^2*(N:ℝ))))/δ := by
        dsimp [K]
        ring
  have hWindow : Q.real (Ioc x (x+δ)) ≤ C*Real.sqrt δ := hConc x δ hδ.le
  rw [hSqrt,← div_eq_mul_inv] at hWindow
  refine ⟨sub_nonneg.mpr (measureReal_poissonCountNormalizedSwitchBridgeEnergy_truncation_bracket hN x hδ).1,?_⟩
  change Q.real (Ioi x)-QN.real (Ioi x) ≤ (C+K)/r
  rw [add_div]
  linarith

end NHBandPoisson.PlanarPoissonSample
