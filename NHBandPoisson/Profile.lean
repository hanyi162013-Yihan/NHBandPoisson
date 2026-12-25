module

public import NHBandPoisson.Delocalization

/-! Deterministic consequences of the log-mass bound in Section 2.4. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- Bound on all differences of the block log-masses, with positivity explicit. -/
def FlatLogMass (v : BandVector W ℓ) (r : ℝ) : Prop :=
  (∀ b, 0 < blockMass v b) ∧
    ∀ b c, Real.log (blockMass v b) - Real.log (blockMass v c) ≤ r

/-- Equations below (2.9), written for a unit vector. -/
theorem blockMass_bounds {v : BandVector W ℓ} (hv : totalMass v = 1)
    {r : ℝ} (hflat : FlatLogMass v r) (hℓ : 0 < ℓ) (b : Fin ℓ) :
    Real.exp (-r) / (ℓ : ℝ) ≤ blockMass v b ∧
      blockMass v b ≤ Real.exp r / (ℓ : ℝ) := by
  have hratio (i j : Fin ℓ) : blockMass v i ≤ Real.exp r * blockMass v j := by
    apply (div_le_iff₀ (hflat.1 j)).1
    apply (Real.log_le_iff_le_exp (div_pos (hflat.1 i) (hflat.1 j))).1
    rw [Real.log_div (hflat.1 i).ne' (hflat.1 j).ne']
    exact hflat.2 i j
  have hupper :
      (∑ _c : Fin ℓ, blockMass v b) ≤
        ∑ c : Fin ℓ, Real.exp r * blockMass v c :=
    Finset.sum_le_sum fun c _ ↦ hratio b c
  have hlower :
      (∑ c : Fin ℓ, blockMass v c) ≤
        ∑ _c : Fin ℓ, Real.exp r * blockMass v b :=
    Finset.sum_le_sum fun c _ ↦ hratio c b
  have hcard : 0 < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  change (∑ c : Fin ℓ, blockMass v c) = 1 at hv
  rw [← Finset.mul_sum, hv, mul_one] at hupper
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hupper hlower
  rw [hv] at hlower
  constructor
  · rw [Real.exp_neg, div_le_iff₀ hcard, inv_le_iff_one_le_mul₀ (Real.exp_pos r)]
    linarith only [show 1 ≤ blockMass v b * (ℓ : ℝ) * Real.exp r by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hlower]
  · exact (le_div_iff₀ hcard).2 (by simpa only [mul_comm] using hupper)

/-- The relative block-mass error vanishes as the log-mass range goes to zero. -/
theorem relativeBlockError_le_of_flatLogMass {v : BandVector W ℓ} (hv : totalMass v = 1)
    {r : ℝ} (hflat : FlatLogMass v r) (hℓ : 0 < ℓ) :
    relativeBlockError v ≤ Real.exp r - 1 := by
  have hr : 0 ≤ r := by
    have h := hflat.2 ⟨0, hℓ⟩ ⟨0, hℓ⟩
    rwa [sub_self] at h
  have hcard : 0 < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hexp₁ := Real.add_one_le_exp r
  have hexp₂ := Real.add_one_le_exp (-r)
  refine (relativeBlockError_le_iff (by linarith)).2 fun b ↦ ?_
  obtain ⟨hlower, hupper⟩ := blockMass_bounds hv hflat hℓ b
  have hlower' := (div_le_iff₀ hcard).1 hlower
  have hupper' := (le_div_iff₀ hcard).1 hupper
  rw [mul_comm (blockMass v b)] at hlower' hupper'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A flat profile and a bound on each within-block coordinate give the finite-size
supremum bound used in the proof of Theorem 1.1. -/
theorem supNorm_sq_le_of_flatLogMass {v : BandVector W ℓ} (hv : totalMass v = 1)
    {r q : ℝ} (hflat : FlatLogMass v r) (hℓ : 0 < ℓ) (hq : 0 ≤ q)
    (hcoord : ∀ i : Site W ℓ, ‖v i‖ ^ 2 ≤ q * blockMass v i.1) :
    ‖v‖ ^ 2 ≤ q * (Real.exp r / (ℓ : ℝ)) := by
  apply (Real.le_sqrt (norm_nonneg _) (by positivity)).1
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
  intro i
  apply Real.le_sqrt_of_sq_le
  exact (hcoord i).trans (mul_le_mul_of_nonneg_left (blockMass_bounds hv hflat hℓ i.1).2 hq)

/-- The ratio inequalities enforce positive masses for a normalized vector. -/
theorem flatLogMass_iff_ratios {v : BandVector W ℓ} (hv : totalMass v = 1) (r : ℝ) :
    FlatLogMass v r ↔ ∀ b c, blockMass v b ≤ Real.exp r * blockMass v c := by
  have hlog {b c : Fin ℓ} (hb : 0 < blockMass v b) (hc : 0 < blockMass v c) :
      Real.log (blockMass v b) - Real.log (blockMass v c) ≤ r ↔
        blockMass v b ≤ Real.exp r * blockMass v c := by
    rw [← Real.log_div hb.ne' hc.ne', Real.log_le_iff_le_exp (div_pos hb hc),
      div_le_iff₀ hc]
  constructor
  · intro h b c
    exact (hlog (h.1 b) (h.1 c)).mp (h.2 b c)
  · intro h
    have hpos (c : Fin ℓ) : 0 < blockMass v c := by
      by_contra! hnonpos
      have hsum : totalMass v ≤ 0 := by
        unfold totalMass
        exact Finset.sum_nonpos fun b _ ↦ (h b c).trans
          (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hnonpos)
      linarith
    exact ⟨hpos, fun b c ↦ (hlog (hpos b) (hpos c)).mpr (h b c)⟩

/-- A right bulk eigenvector has either a mass ratio larger than eʳ or a squared
coordinate larger than q times its block mass. -/
def profileRightBad (δ r q : ℝ) : Set (BandMatrix W ℓ) :=
  (⋃ b : Fin ℓ, ⋃ c : Fin ℓ,
    rightBad δ (fun v ↦ blockMass v b - Real.exp r * blockMass v c) 0) ∪
  (⋃ i : Site W ℓ, rightBad δ (fun v ↦ ‖v i‖ ^ 2 - q * blockMass v i.1) 0)

theorem measurableSet_profileRightBad (δ r q : ℝ) :
    MeasurableSet (profileRightBad (W := W) (ℓ := ℓ) δ r q) := by
  refine (MeasurableSet.iUnion fun b ↦ MeasurableSet.iUnion fun c ↦ ?_).union
    (MeasurableSet.iUnion fun i ↦ ?_)
  · exact measurableSet_rightBad
      ((continuous_blockMass b).sub (continuous_const.mul (continuous_blockMass c)))
  · exact measurableSet_rightBad
      (((continuous_apply i).norm.pow 2).sub (continuous_const.mul (continuous_blockMass i.1)))

theorem profileControl_of_not_mem {A : BandMatrix W ℓ} {δ r q : ℝ}
    (hA : A ∉ profileRightBad δ r q) {z : ℂ} {v : BandVector W ℓ}
    (hz : z ∈ bulk δ) (hv : totalMass v = 1) (he : RightEigenpair A z v) :
    FlatLogMass v r ∧ ∀ i : Site W ℓ, ‖v i‖ ^ 2 ≤ q * blockMass v i.1 := by
  constructor
  · apply (flatLogMass_iff_ratios hv r).2
    intro b c
    by_contra! hratio
    exact hA (Or.inl (Set.mem_iUnion.2 ⟨b, Set.mem_iUnion.2
      ⟨c, z, hz, v, hv, he, sub_pos.mpr hratio⟩⟩))
  · intro i
    by_contra! hcoord
    exact hA (Or.inr (Set.mem_iUnion.2 ⟨i, z, hz, v, hv, he, sub_pos.mpr hcoord⟩))

/-- Apply the paper's profile bounds to any continuous observable of a unit vector. -/
theorem measure_bad_le_twice_profileRightBad {δ r q t : ℝ}
    {observable : BandVector W ℓ → ℝ} (ho : Continuous observable)
    (hcontrol : ∀ v : BandVector W ℓ, totalMass v = 1 → FlatLogMass v r →
      (∀ i : Site W ℓ, ‖v i‖ ^ 2 ≤ q * blockMass v i.1) → observable v ≤ t) :
    matrixLaw W ℓ (bad δ observable t) ≤ 2 * matrixLaw W ℓ (profileRightBad δ r q) := by
  apply (measure_bad_le_twice_rightBad ho).trans
  gcongr
  rintro A ⟨z, hz, v, hv, he, ht⟩
  by_contra hA
  obtain ⟨hflat, hcoord⟩ := profileControl_of_not_mem hA hz hv he
  exact (not_lt_of_ge (hcontrol v hv hflat hcoord)) ht

end NHBandPoisson
