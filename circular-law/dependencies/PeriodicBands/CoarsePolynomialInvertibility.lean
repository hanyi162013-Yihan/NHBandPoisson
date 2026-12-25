module

public import PeriodicBands.CoarseOriginalMatrix
public import PeriodicBands.OriginalSchurPrefixStep

/-! # Polynomial invertibility of a fixed number of original equal-width blocks

This closes the least-singular-value prefix induction for the concrete
nested original-law construction. The exposed off-block cap is retained
explicitly; its second-moment probability is handled separately.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 8000000

def coarseInverseExponent : ℕ → ℕ
  | 0 => 2
  | r + 1 => 30 * coarseInverseExponent r + 53

theorem coarseInverseExponent_ge_two (r : ℕ) : 2 ≤ coarseInverseExponent r := by
  cases r with
  | zero => exact le_rfl
  | succ r => simp only [coarseInverseExponent]; omega

def coarseLeastSingularRate (w : ℕ) : ℝ :=
  (1 + Real.log (w : ℝ)) * Real.sqrt ((1 + Real.log (w : ℝ)) / w)

theorem coarseLeastSingularRate_nonneg {w : ℕ} (hw : 0 < w) : 0 ≤ coarseLeastSingularRate w := by
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hLog := Real.log_nonneg hw1
  dsimp only [coarseLeastSingularRate]
  positivity

theorem finite_family_original_coarse_polynomial_invertibility
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → RealEntryLaw)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) (r : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ tags : ℕ → Fin (n + 1) → Fin (n + 1) → F,
      ∀ θ : ℕ → Fin (n + 1) → Fin (n + 1) → ℝ,
      (∀ k < r, ∀ i j, θ k i j ∈ Set.Icc ell L) →
      ∀ (Ω : Type*) [MeasurableSpace Ω], ∀ μ : Measure Ω, ∀ _hμ : IsProbabilityMeasure μ,
      ∀ off : Ω → CoarseBlockOutsideData (n + 1) r, Measurable off →
      (originalCoarseSampleLaw μ laws (n + 1) tags r).real
        {z | ¬IsUnit (coarseOriginalMatrix (n + 1) θ r off z) ∨
          ((n + 1 : ℕ) : ℝ) ^ coarseInverseExponent r <
            ‖(coarseOriginalMatrix (n + 1) θ r off z)⁻¹‖} ≤
        min 1 ((r : ℝ) * μ.real {ω | ((n + 1 : ℕ) : ℝ) ^ 2 <
            coarseOutsideNorm (n + 1) r (off ω)} + K * coarseLeastSingularRate (n + 1)) := by
  induction r with
  | zero =>
      refine ⟨1, by norm_num, Filter.Eventually.of_forall ?_⟩
      intro n tags θ hθ Ω _mΩ μ hμ off hOff
      letI : IsProbabilityMeasure μ := hμ
      have hEmpty : {z | ¬IsUnit (coarseOriginalMatrix (n + 1) θ 0 off z) ∨
          ((n + 1 : ℕ) : ℝ) ^ coarseInverseExponent 0 <
            ‖(coarseOriginalMatrix (n + 1) θ 0 off z)⁻¹‖} = ∅ := by
        ext z
        have hUnit : IsUnit (coarseOriginalMatrix (n + 1) θ 0 off z) := by
          have hEq : coarseOriginalMatrix (n + 1) θ 0 off z = 1 := by
            ext i j
            exact Fin.elim0 i
          rw [hEq]
          exact isUnit_one
        have hInv : (coarseOriginalMatrix (n + 1) θ 0 off z)⁻¹ = 0 := by
          ext i j
          exact Fin.elim0 i
        simp only [Set.mem_ofPred_eq, hUnit, not_true_eq_false, hInv, norm_zero,
          false_or, Set.mem_empty_iff_false]
        exact iff_false_intro (not_lt_of_ge
          (show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ coarseInverseExponent 0 by positivity))
      rw [hEmpty, measureReal_empty]
      apply le_min (by norm_num)
      simpa only [Nat.cast_zero, zero_mul, zero_add, one_mul] using
        coarseLeastSingularRate_nonneg (show 0 < n + 1 by omega)
  | succ r ih =>
      obtain ⟨K₀, hK₀, hOld⟩ := ih
      obtain ⟨K₁, hK₁, hStep⟩ := finite_family_original_schur_prefix_step laws hell hL (coarseInverseExponent r)
      refine ⟨K₀ + K₁, by positivity, ?_⟩
      filter_upwards [hOld, hStep, eventually_ge_atTop 1] with n hOld hStep hn
      intro tags θ hθ Ω _mΩ μ hμ off hOff
      letI : IsProbabilityMeasure μ := hμ
      let w := n + 1
      let a := coarseInverseExponent r
      let ν := originalCoarseSampleLaw μ laws w tags r
      let A := coarseOriginalMatrix w θ r (fun ω => (off ω).1)
      let B := fun z : CoarseBlockSamples Ω w r => (off (coarseOutside w r z)).2.1
      let C := fun z : CoarseBlockSamples Ω w r => (off (coarseOutside w r z)).2.2.1
      let D := fun z : CoarseBlockSamples Ω w r => (off (coarseOutside w r z)).2.2.2
      let BadOld := {z : CoarseBlockSamples Ω w r | ¬IsUnit (A z) ∨ (w : ℝ) ^ a < ‖(A z)⁻¹‖}
      let BadOff := {ω : Ω | (w : ℝ) ^ 2 < coarseOutsideNorm w (r + 1) (off ω)}
      let p := μ.real BadOff
      have hw : 0 < w := by dsimp only [w]; omega
      have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
      have hCapPower : (w : ℝ) ^ 2 ≤ (w : ℝ) ^ a :=
        pow_le_pow_right₀ hw1 (coarseInverseExponent_ge_two r)
      have hA : Measurable A := coarseOriginalMatrix_measurable w θ r _ hOff.fst
      have hData := hOff.comp (coarseOutside_measurable (Ω := Ω) w r)
      have hB : Measurable B := hData.snd.fst
      have hC : Measurable C := hData.snd.snd.fst
      have hD : Measurable D := hData.snd.snd.snd
      have hBadOff : MeasurableSet BadOff := measurableSet_lt measurable_const
        ((coarseOutsideNorm_measurable w (r + 1)).comp hOff)
      have hMP := coarseOutside_measurePreserving μ laws w tags r
      have hOffEq : ν.real ((coarseOutside w r) ⁻¹' BadOff) = p :=
        congrArg ENNReal.toReal (hMP.measure_preimage hBadOff.nullMeasurableSet)
      have hBadSub : SchurPrefixBadEvent A B C D (w : ℝ) a ⊆
          BadOld ∪ (coarseOutside w r) ⁻¹' BadOff := by
        intro z hz
        by_contra hNot
        have hNotOld : z ∉ BadOld := fun h => hNot (Or.inl h)
        have hNotOff : coarseOutside w r z ∉ BadOff := fun h => hNot (Or.inr h)
        have hOldGood : IsUnit (A z) ∧ ‖(A z)⁻¹‖ ≤ (w : ℝ) ^ a := by
          simpa only [BadOld, Set.mem_ofPred_eq, not_or, not_not, not_lt] using hNotOld
        have hCap : coarseOutsideNorm w (r + 1) (off (coarseOutside w r z)) ≤ (w : ℝ) ^ 2 :=
          le_of_not_gt hNotOff
        have hComp := coarseOutsideNorm_components w r (off (coarseOutside w r z))
        rcases hz with hz | hz | hz | hz | hz
        · exact hz hOldGood.1
        · exact not_lt_of_ge hOldGood.2 hz
        · exact not_lt_of_ge (hComp.2.1.trans (hCap.trans hCapPower)) hz
        · exact not_lt_of_ge (hComp.2.2.1.trans (hCap.trans hCapPower)) hz
        · exact not_lt_of_ge (hComp.2.2.2.trans (hCap.trans hCapPower)) hz
      have hPrevCapSub : {ω : Ω | (w : ℝ) ^ 2 < coarseOutsideNorm w r (off ω).1} ⊆ BadOff := by
        intro ω hω
        exact lt_of_lt_of_le hω (coarseOutsideNorm_components w r (off ω)).1
      have hOldBound : ν.real BadOld ≤ (r : ℝ) * p + K₀ * coarseLeastSingularRate w := by
        have h := hOld tags θ (fun k hk => hθ k (by omega)) Ω μ hμ (fun ω => (off ω).1) hOff.fst
        apply (h.trans (min_le_right _ _)).trans
        exact add_le_add (mul_le_mul_of_nonneg_left
          (measureReal_mono (μ := μ) (h₂ := measure_ne_top _ _) hPrevCapSub) (Nat.cast_nonneg r)) le_rfl
      have hBadBound : ν.real (SchurPrefixBadEvent A B C D (w : ℝ) a) ≤
          (r + 1 : ℕ) * p + K₀ * coarseLeastSingularRate w := by
        apply (measureReal_mono (μ := ν) (h₂ := measure_ne_top _ _) hBadSub).trans
        apply (measureReal_union_le BadOld ((coarseOutside w r) ⁻¹' BadOff)).trans
        rw [hOffEq]
        have h := add_le_add_right hOldBound p
        push_cast
        nlinarith
      have hFresh := hStep (tags r) (θ r) (hθ r (by omega))
        (CoarseBlockSamples Ω w r) (CoarseBlockIndex w r) ν inferInstance A B C D hA hB hC hD
      apply le_min (measureReal_le_one (μ := originalCoarseSampleLaw μ laws w tags (r + 1)))
      have hFreshBound := hFresh.trans (min_le_right _ _)
      change (originalCoarseSampleLaw μ laws w tags (r + 1)).real
        {z | ¬IsUnit (coarseOriginalMatrix w θ (r + 1) off z) ∨
          (w : ℝ) ^ coarseInverseExponent (r + 1) < ‖(coarseOriginalMatrix w θ (r + 1) off z)⁻¹‖} ≤
          (r + 1 : ℕ) * p + (K₀ + K₁) * coarseLeastSingularRate w
      have hRateEq : K₁ * (1 + Real.log (w : ℝ)) * Real.sqrt ((1 + Real.log (w : ℝ)) / w) =
          K₁ * coarseLeastSingularRate w := by simp only [coarseLeastSingularRate, mul_assoc]
      change (originalCoarseSampleLaw μ laws w tags (r + 1)).real
        {z | ¬IsUnit (coarseOriginalMatrix w θ (r + 1) off z) ∨
          (w : ℝ) ^ coarseInverseExponent (r + 1) < ‖(coarseOriginalMatrix w θ (r + 1) off z)⁻¹‖} ≤
          ν.real (SchurPrefixBadEvent A B C D (w : ℝ) a) +
            K₁ * (1 + Real.log (w : ℝ)) * Real.sqrt ((1 + Real.log (w : ℝ)) / w) at hFreshBound
      rw [hRateEq] at hFreshBound
      exact hFreshBound.trans (by nlinarith [hBadBound])

end PeriodicBands
