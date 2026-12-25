module

public import PeriodicBands.VariableOriginalMatrix
public import PeriodicBands.VariableCrossEnergy
public import PeriodicBands.CoarseQuantileParameters
public import PeriodicBands.ComparableSchurQuantileStep

/-! # Joint original-law singular control for a fixed number of comparable blocks

The widths may all differ. Prefix norm bounds, the quantile invariant,
and the probability budgets use the common ambient dimension M.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 10000000

def variableInverseExponent : ℕ → ℕ
  | 0 => 2
  | r + 1 => 60 * variableInverseExponent r + 53

theorem variableInverseExponent_ge_two (r : ℕ) : 2 ≤ variableInverseExponent r := by
  cases r with
  | zero => exact le_rfl
  | succ r => simp only [variableInverseExponent]; omega

theorem finite_family_original_variable_joint_quantiles
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → RealEntryLaw)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, 0 < R → ∀ r : ℕ,
      ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ M : ℕ in atTop,
      ∀ v : ℕ → ℕ, variableBlockDimension v r ≤ M →
      (∀ k < r, v k ≤ M ∧ M ≤ R * v k) → ∀ q₀ : ℕ, 2 ≤ q₀ →
      ∀ tags : (k : ℕ) → Fin (v k) → Fin (v k) → F,
      ∀ θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℝ,
      (∀ k < r, ∀ i j, θ k i j ∈ Set.Icc ell L) →
      ∀ (Ω : Type*) [MeasurableSpace Ω], ∀ μ : Measure Ω, ∀ _hμ : IsProbabilityMeasure μ,
      ∀ off : Ω → VariableBlockOutsideData v r, Measurable off →
      ∀ H : Ω → ℝ, Measurable H → (∀ ω, 1 ≤ H ω) →
      (∀ ω, variableCrossEnergy v r (off ω) ≤ H ω ^ 2 * M) →
      (originalVariableBlockLaw μ laws v tags r).real
        {z | ¬IsUnit (variableOriginalMatrix v θ r off z) ∨
          (M : ℝ) ^ variableInverseExponent r < ‖(variableOriginalMatrix v θ r off z)⁻¹‖ ∨
          ¬MatrixQuantileBound M (coarseQuantileIndex q₀ r) (coarsePowerQuantileConstant c r)
            (H (variableOutside v r z)) (5 ^ r) (variableOriginalMatrix v θ r off z)⁻¹} ≤
        min 1 ((r : ℝ) * μ.real {ω | (M : ℝ) ^ 2 < variableOutsideNorm v r (off ω)} +
          C₀ * coarseLeastSingularRate M + 3 * r * (M : ℝ) ^ 2 * Real.exp (-c * q₀)) := by
  obtain ⟨c, hc, hStep⟩ := finite_family_original_comparable_schur_quantile_step laws hell hL
  refine ⟨c, hc, ?_⟩
  intro R hR r
  induction r with
  | zero =>
      refine ⟨1, by norm_num, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with M hM
      intro v hDim hAspect q₀ hq₀ tags θ hθ Ω _mΩ μ hμ off hOff H hH hH1 hEnergy
      letI : IsProbabilityMeasure μ := hμ
      have hEmpty : {z | ¬IsUnit (variableOriginalMatrix v θ 0 off z) ∨
          (M : ℝ) ^ variableInverseExponent 0 < ‖(variableOriginalMatrix v θ 0 off z)⁻¹‖ ∨
          ¬MatrixQuantileBound M (coarseQuantileIndex q₀ 0) (coarsePowerQuantileConstant c 0)
            (H (variableOutside v 0 z)) (5 ^ 0) (variableOriginalMatrix v θ 0 off z)⁻¹} = ∅ := by
        ext z
        have hEq : variableOriginalMatrix v θ 0 off z = 1 := by ext i j; exact Fin.elim0 i
        have hUnit : IsUnit (variableOriginalMatrix v θ 0 off z) := hEq.symm ▸ isUnit_one
        have hInv : (variableOriginalMatrix v θ 0 off z)⁻¹ = 0 := by ext i j; exact Fin.elim0 i
        have hQuant : MatrixQuantileBound M (coarseQuantileIndex q₀ 0) (coarsePowerQuantileConstant c 0)
            (H (variableOutside v 0 z)) (5 ^ 0) (variableOriginalMatrix v θ 0 off z)⁻¹ := by
          rw [hInv]
          exact matrix_zero_quantile_bound _ _ _ (by linarith [(coarsePowerQuantileConstant_bounds c 0).1])
            (by linarith [hH1 (variableOutside v 0 z)])
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false]
        apply iff_false_intro
        intro hz
        rcases hz with hz | hz | hz
        · exact hz hUnit
        · rw [hInv, norm_zero] at hz
          exact not_lt_of_ge (show (0 : ℝ) ≤ (M : ℝ) ^ variableInverseExponent 0 by positivity) hz
        · exact hz hQuant
      rw [hEmpty, measureReal_empty]
      apply le_min (by norm_num)
      simpa only [Nat.cast_zero, zero_mul, zero_add, add_zero, mul_zero, one_mul] using
        coarseLeastSingularRate_nonneg (show 0 < M by omega)
  | succ r ih =>
      obtain ⟨C₀, hC₀, hOld⟩ := ih
      obtain ⟨C₁, hC₁, hOne⟩ := hStep R hR (variableInverseExponent r)
      refine ⟨C₀ + C₁, by positivity, ?_⟩
      filter_upwards [hOld, hOne, eventually_ge_atTop 1] with M hOld hOne hM
      intro v hDim hAspect q₀ hq₀ tags θ hθ Ω _mΩ μ hμ off hOff H hH hH1 hEnergy
      letI : IsProbabilityMeasure μ := hμ
      let a := variableInverseExponent r
      let Q := coarseQuantileIndex q₀ r
      let K := coarsePowerQuantileConstant c r
      let ν := originalVariableBlockLaw μ laws v tags r
      let A := variableOriginalMatrix v θ r (fun ω => (off ω).1)
      let B := fun z : VariableBlockSamples Ω v r => (off (variableOutside v r z)).2.1
      let C := fun z : VariableBlockSamples Ω v r => (off (variableOutside v r z)).2.2.1
      let D := fun z : VariableBlockSamples Ω v r => (off (variableOutside v r z)).2.2.2
      let J := fun z : VariableBlockSamples Ω v r => H (variableOutside v r z)
      let BadOld := {z : VariableBlockSamples Ω v r | ¬IsUnit (A z) ∨ (M : ℝ) ^ a < ‖(A z)⁻¹‖ ∨
        ¬MatrixQuantileBound M Q K (J z) (5 ^ r) (A z)⁻¹}
      let BadOff := {ω : Ω | (M : ℝ) ^ 2 < variableOutsideNorm v (r + 1) (off ω)}
      let p := μ.real BadOff
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
      have hPrefixDim : variableBlockDimension v r ≤ M := by
        change variableBlockDimension v r + v r ≤ M at hDim
        omega
      have hwM := (hAspect r (by omega)).1
      have hFreshAspect := (hAspect r (by omega)).2
      have hQ : 2 ≤ Q := hq₀.trans (coarseQuantileIndex_ge q₀ r)
      have hdp : 1 ≤ 5 ^ r := Nat.one_le_pow _ _ (by omega)
      have hK := coarsePowerQuantileConstant_bounds c r
      have hCapPower : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ a :=
        pow_le_pow_right₀ hM1 (variableInverseExponent_ge_two r)
      have hA : Measurable A := variableOriginalMatrix_measurable v θ r _ hOff.fst
      have hData := hOff.comp (variableOutside_measurable (Ω := Ω) v r)
      have hB : Measurable B := hData.snd.fst
      have hC : Measurable C := hData.snd.snd.fst
      have hD : Measurable D := hData.snd.snd.snd
      have hJ : Measurable J := hH.comp (variableOutside_measurable v r)
      have hBE (z : VariableBlockSamples Ω v r) : (∑ i, ∑ j, ‖B z i j‖ ^ 2) ≤ J z ^ 2 * M :=
        (variableCrossEnergy_components v r (off (variableOutside v r z))).2.1.trans (hEnergy _)
      have hCE (z : VariableBlockSamples Ω v r) : (∑ i, ∑ j, ‖C z i j‖ ^ 2) ≤ J z ^ 2 * M :=
        (variableCrossEnergy_components v r (off (variableOutside v r z))).2.2.trans (hEnergy _)
      have hPrevEnergy (ω : Ω) : variableCrossEnergy v r (off ω).1 ≤ H ω ^ 2 * M :=
        (variableCrossEnergy_components v r (off ω)).1.trans (hEnergy ω)
      have hBadOff : MeasurableSet BadOff := measurableSet_lt measurable_const
        ((variableOutsideNorm_measurable v (r + 1)).comp hOff)
      have hOffEq : ν.real ((variableOutside v r) ⁻¹' BadOff) = p :=
        congrArg ENNReal.toReal ((variableOutside_measurePreserving μ laws v tags r).measure_preimage hBadOff.nullMeasurableSet)
      have hBadSub : SchurQuantilePrefixBadEvent A B C D (M : ℝ) a M Q (5 ^ r) K J ⊆
          BadOld ∪ (variableOutside v r) ⁻¹' BadOff := by
        intro z hz
        by_contra hNot
        have hNotOld : z ∉ BadOld := fun h => hNot (Or.inl h)
        have hNotOff : variableOutside v r z ∉ BadOff := fun h => hNot (Or.inr h)
        have hCap : variableOutsideNorm v (r + 1) (off (variableOutside v r z)) ≤ (M : ℝ) ^ 2 := le_of_not_gt hNotOff
        have hComp := variableOutsideNorm_components v r (off (variableOutside v r z))
        rcases hz with hz | hz
        · rcases hz with hz | hz | hz | hz | hz
          · exact hNotOld (Or.inl hz)
          · exact hNotOld (Or.inr (Or.inl hz))
          · exact not_lt_of_ge (hComp.2.1.trans (hCap.trans hCapPower)) hz
          · exact not_lt_of_ge (hComp.2.2.1.trans (hCap.trans hCapPower)) hz
          · exact not_lt_of_ge (hComp.2.2.2.trans (hCap.trans hCapPower)) hz
        · exact hNotOld (Or.inr (Or.inr hz))
      have hPrevCapSub : {ω : Ω | (M : ℝ) ^ 2 < variableOutsideNorm v r (off ω).1} ⊆ BadOff := by
        intro ω hω
        exact lt_of_lt_of_le hω (variableOutsideNorm_components v r (off ω)).1
      have hOldBound : ν.real BadOld ≤ (r : ℝ) * p + C₀ * coarseLeastSingularRate M +
          3 * r * (M : ℝ) ^ 2 * Real.exp (-c * q₀) := by
        have h := hOld v hPrefixDim (fun k hk => hAspect k (by omega)) q₀ hq₀ tags θ
          (fun k hk => hθ k (by omega)) Ω μ hμ (fun ω => (off ω).1) hOff.fst H hH hH1 hPrevEnergy
        apply (h.trans (min_le_right _ _)).trans
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
          (measureReal_mono (μ := μ) (h₂ := measure_ne_top _ _) hPrevCapSub) (Nat.cast_nonneg r)) le_rfl) le_rfl
      have hBadBound : ν.real (SchurQuantilePrefixBadEvent A B C D (M : ℝ) a M Q (5 ^ r) K J) ≤
          (r + 1 : ℕ) * p + C₀ * coarseLeastSingularRate M + 3 * r * (M : ℝ) ^ 2 * Real.exp (-c * q₀) := by
        apply (measureReal_mono (μ := ν) (h₂ := measure_ne_top _ _) hBadSub).trans
        apply (measureReal_union_le BadOld ((variableOutside v r) ⁻¹' BadOff)).trans
        rw [hOffEq]
        have h := add_le_add_right hOldBound p
        push_cast
        nlinarith
      have hFresh := hOne (v r) hwM hFreshAspect Q (5 ^ r) hQ hdp K hK.1 hK.2 (tags r) (θ r)
        (hθ r (by omega)) (VariableBlockSamples Ω v r) (VariableBlockIndex v r) ν inferInstance
        A B C D hA hB hC hD J hJ (fun z => hH1 _) hBE hCE
      apply le_min (measureReal_le_one (μ := originalVariableBlockLaw μ laws v tags (r + 1)))
      have hFreshBound := hFresh.trans (min_le_right _ _)
      have hdEq : 5 * 5 ^ r = 5 ^ (r + 1) := by rw [pow_succ]; omega
      rw [hdEq] at hFreshBound
      change (originalVariableBlockLaw μ laws v tags (r + 1)).real
        {z | ¬IsUnit (variableOriginalMatrix v θ (r + 1) off z) ∨
          (M : ℝ) ^ variableInverseExponent (r + 1) < ‖(variableOriginalMatrix v θ (r + 1) off z)⁻¹‖ ∨
          ¬MatrixQuantileBound M (coarseQuantileIndex q₀ (r + 1)) (coarsePowerQuantileConstant c (r + 1))
            (H (variableOutside v (r + 1) z)) (5 ^ (r + 1)) (variableOriginalMatrix v θ (r + 1) off z)⁻¹} ≤
          ν.real (SchurQuantilePrefixBadEvent A B C D (M : ℝ) a M Q (5 ^ r) K J) +
            C₁ * coarseLeastSingularRate M + 3 * (M : ℝ) ^ 2 * Real.exp (-c * Q) at hFreshBound
      have hExp : Real.exp (-c * Q) ≤ Real.exp (-c * q₀) := by
        apply Real.exp_le_exp.mpr
        have hqR : (q₀ : ℝ) ≤ Q := by exact_mod_cast (coarseQuantileIndex_ge q₀ r)
        nlinarith
      have hFreshError := mul_le_mul_of_nonneg_left hExp (show 0 ≤ 3 * (M : ℝ) ^ 2 by positivity)
      have h := hFreshBound.trans (add_le_add (add_le_add hBadBound le_rfl) hFreshError)
      change (originalVariableBlockLaw μ laws v tags (r + 1)).real
        {z | ¬IsUnit (variableOriginalMatrix v θ (r + 1) off z) ∨
          (M : ℝ) ^ variableInverseExponent (r + 1) < ‖(variableOriginalMatrix v θ (r + 1) off z)⁻¹‖ ∨
          ¬MatrixQuantileBound M (coarseQuantileIndex q₀ (r + 1)) (coarsePowerQuantileConstant c (r + 1))
            (H (variableOutside v (r + 1) z)) (5 ^ (r + 1)) (variableOriginalMatrix v θ (r + 1) off z)⁻¹} ≤
          (r + 1 : ℕ) * p + (C₀ + C₁) * coarseLeastSingularRate M +
            3 * (r + 1 : ℕ) * (M : ℝ) ^ 2 * Real.exp (-c * q₀)
      apply h.trans_eq
      push_cast
      ring

end PeriodicBands
