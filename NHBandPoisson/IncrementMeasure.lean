module

public import NHBandPoisson.GibbsRangeScale
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Identify the pinned log profile with the additive hyperplane of ring increments. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

/-- Add the pinned zero coordinate at the initial block. -/
def pinnedRealProfile {k : ℕ} (x : Fin k → ℝ) : Fin (k + 1) → ℝ := Fin.cons 0 x

@[simp] theorem pinnedRealProfile_zero {k : ℕ} (x : Fin k → ℝ) (h : 0 < k + 1) :
    pinnedRealProfile x ⟨0, h⟩ = 0 := rfl

@[simp] theorem pinnedRealProfile_at_zero {k : ℕ} (x : Fin k → ℝ) :
    pinnedRealProfile x 0 = 0 := rfl

@[simp] theorem pinnedRealProfile_succ {k : ℕ} (x : Fin k → ℝ) (j : Fin k) :
    pinnedRealProfile x j.succ = x j := rfl

/-- Cyclic differences of a log profile whose first block is pinned. -/
noncomputable def pinnedIncrementLinearMap (k : ℕ) :
    (Fin k → ℝ) →ₗ[ℝ] RingIncrements (k + 1) where
  toFun x := ⟨logMassIncrements (pinnedRealProfile x), sum_logMassIncrements _⟩
  map_add' x y := by
    apply Subtype.ext
    funext b
    change logMassIncrements (pinnedRealProfile (x + y)) b =
      logMassIncrements (pinnedRealProfile x) b + logMassIncrements (pinnedRealProfile y) b
    have h : pinnedRealProfile (x + y) = pinnedRealProfile x + pinnedRealProfile y := by
      funext j
      refine Fin.cases ?_ (fun a ↦ ?_) j <;> simp
    rw [h]
    unfold logMassIncrements
    simp only [Pi.add_apply]
    ring
  map_smul' a x := by
    apply Subtype.ext
    funext b
    change logMassIncrements (pinnedRealProfile (a • x)) b = a * logMassIncrements (pinnedRealProfile x) b
    have h : pinnedRealProfile (a • x) = a • pinnedRealProfile x := by
      funext j
      refine Fin.cases ?_ (fun b ↦ ?_) j <;> simp [Pi.smul_apply]
    rw [h]
    unfold logMassIncrements
    simp only [Pi.smul_apply, smul_eq_mul, mul_sub]

theorem pinnedIncrementLinearMap_bijective (k : ℕ) :
    Function.Bijective (pinnedIncrementLinearMap k) := by
  constructor
  · intro x y h
    funext a
    have he := congrArg (fun p : RingIncrements (k + 1) ↦ ∑ i ∈ prefixBonds a.succ, p.val i) h
    change (∑ i ∈ prefixBonds a.succ, logMassIncrements (pinnedRealProfile x) i) =
      ∑ i ∈ prefixBonds a.succ, logMassIncrements (pinnedRealProfile y) i at he
    simpa only [sum_prefixBonds_logMassIncrements, pinnedRealProfile_succ, pinnedRealProfile_zero, sub_zero] using he
  · intro y
    obtain ⟨x, hx⟩ := logMassIncrements_surjective_on_ring y
    let z (i : Fin k) := x i.succ - x 0
    refine ⟨z, Subtype.ext ?_⟩
    change logMassIncrements (pinnedRealProfile z) = y.val
    rw [← hx]
    have hz (i : Fin (k + 1)) : pinnedRealProfile z i = x i - x 0 := by
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp
      · simp [z]
    funext i
    unfold logMassIncrements
    rw [hz, hz]
    ring

/-- The change of variables from the pinned log profile to zero-sum increments. -/
noncomputable def pinnedIncrementEquiv (k : ℕ) :
    (Fin k → ℝ) ≃L[ℝ] RingIncrements (k + 1) :=
  (LinearEquiv.ofBijective (pinnedIncrementLinearMap k) (pinnedIncrementLinearMap_bijective k)).toContinuousLinearEquiv

theorem pinnedIncrementEquiv_val {k : ℕ} (x : Fin k → ℝ) :
    (pinnedIncrementEquiv k x).val = logMassIncrements (pinnedRealProfile x) := rfl

theorem ringLogMassDiff_pinnedIncrementEquiv {k : ℕ} (x : Fin k → ℝ)
    (a b : Fin (k + 1)) :
    ringLogMassDiff (pinnedIncrementEquiv k x) a b = pinnedRealProfile x a - pinnedRealProfile x b :=
  ringLogMassDiff_logMassIncrements _ _ (pinnedIncrementEquiv_val x) a b

/-- Haar measure on the increment hyperplane induced by pinned log coordinates. -/
noncomputable def pinnedIncrementMeasure (k : ℕ) : Measure (RingIncrements (k + 1)) :=
  (volume : Measure (Fin k → ℝ)).map (pinnedIncrementEquiv k)

instance (k : ℕ) : Measure.IsAddHaarMeasure (pinnedIncrementMeasure k) := by
  unfold pinnedIncrementMeasure
  exact (pinnedIncrementEquiv k).isAddHaarMeasure_map volume

theorem lintegral_pinnedIncrementMeasure {k : ℕ} {F : RingIncrements (k + 1) → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ y, F y ∂pinnedIncrementMeasure k) = ∫⁻ x : Fin k → ℝ, F (pinnedIncrementEquiv k x) := by
  rw [pinnedIncrementMeasure, lintegral_map hF (pinnedIncrementEquiv k).continuous.measurable]

end NHBandPoisson
