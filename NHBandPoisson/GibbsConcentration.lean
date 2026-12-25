module

public import NHBandPoisson.GibbsWidthLimits
public import NHBandPoisson.GibbsFiniteness

/-! Log-mass concentration from a polynomial comparison to a bounded-slope Gibbs weight. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

/-- A fixed cube in increments, used in the comparison between weights. -/
def incrementCube (ℓ : ℕ) (η : ℝ) : Set (RingIncrements ℓ) :=
  {y | ∀ i, |y.val i| ≤ η}

theorem measurableSet_incrementCube (ℓ : ℕ) (η : ℝ) : MeasurableSet (incrementCube ℓ η) := by
  have h : incrementCube ℓ η = ⋂ i : Fin ℓ, {y : RingIncrements ℓ | |y.val i| ≤ η} := by
    ext y
    simp [incrementCube]
  rw [h]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le
    (((continuous_apply i).comp continuous_subtype_val).abs.measurable) measurable_const

theorem gibbsComparison_exit_factor_le_half {N x D : ℝ} (hN : 4 ≤ N) (hx : 0 ≤ x) (hxN : x ≤ N)
    (hD : 2 ≤ D) :
    ENNReal.ofReal x * ENNReal.ofReal (2 * Real.exp (-(D * Real.log N))) ≤ (2 : ℝ≥0∞)⁻¹ := by
  have hN₀ : 0 < N := by linarith
  have hbase : 1 ≤ N := by linarith
  rw [← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply ENNReal.ofReal_le_ofReal
  have he : Real.exp (-(D * Real.log N)) = N ^ (-D) := by
    rw [Real.rpow_def_of_pos hN₀, mul_neg, mul_comm]
  rw [he]
  have hp : N ^ (-D) ≤ N ^ (-(2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
  have hf : x * (2 * N ^ (-D)) ≤ N * (2 * N ^ (-(2 : ℝ))) :=
    mul_le_mul hxN (mul_le_mul_of_nonneg_left hp (by norm_num)) (by positivity) hN₀.le
  refine hf.trans ?_
  rw [Real.rpow_neg hN₀.le, Real.rpow_ofNat, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  nlinarith only [mul_nonneg hN₀.le (sub_nonneg.mpr hN)]

theorem gibbsComparison_factor_le {N x E P D : ℝ} (hN : 4 ≤ N) (hx : 0 ≤ x) (hxN : x ≤ N)
    (hD : D = E + 2 * P + 4) :
    (2 : ℝ≥0∞) * ENNReal.ofReal (N ^ P) * ENNReal.ofReal (N ^ P) *
        ((2 * ENNReal.ofReal x) * ENNReal.ofReal (2 * Real.exp (-(D * Real.log N)))) ≤
      ENNReal.ofReal (N ^ (-E)) := by
  have hN₀ : 0 < N := by linarith
  have hbase : 1 ≤ N := by linarith
  have hp : 0 ≤ N ^ P := by positivity
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have he : Real.exp (-(D * Real.log N)) = N ^ (-D) := by
    rw [Real.rpow_def_of_pos hN₀, mul_neg, mul_comm]
  rw [h2, he, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hx4 : 8 * x ≤ N ^ (4 : ℝ) := by
    rw [Real.rpow_ofNat]
    have hN3 : (8 : ℝ) ≤ N ^ 3 := by
      exact (show (8 : ℝ) ≤ 4 ^ 3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hN _)
    exact (mul_le_mul_of_nonneg_left hxN (by norm_num)).trans
      (by simpa only [pow_succ, mul_comm] using mul_le_mul_of_nonneg_right hN3 hN₀.le)
  calc
    _ = (8 * x) * (N ^ P * N ^ P * N ^ (-D)) := by ring
    _ ≤ N ^ (4 : ℝ) * (N ^ P * N ^ P * N ^ (-D)) :=
      mul_le_mul_of_nonneg_right hx4 (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hN₀, ← Real.rpow_add hN₀, ← Real.rpow_add hN₀]
      congr 1
      linarith only [hD]

/-- The reference-weight proof needs a uniform log-slope bound and polynomial
comparison factors. It gives all polynomially decaying log-mass tails at the
scale with a quadratic correction. -/
theorem exists_gibbsComparison_rangeTail {δ L η E P : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hL : 0 ≤ L) (hη : 0 < η) (hE : 0 < E) (hP : 0 ≤ P) :
    ∃ (C : ℝ) (W₀ : ℕ), 0 < C ∧ ∀ (W k : ℕ), W₀ ≤ W → 4 ≤ k + 1 → k + 1 ≤ W →
      ∀ q : ℝ, 0 ≤ q → q ≤ 1 - δ →
      ∀ {H : RingIncrements (k + 1) → ℝ} {F : RingIncrements (k + 1) → ℝ≥0∞},
        Measurable H → Measurable F →
        (∀ y z, H y - H z ≤ L * ∑ i, |y.val i - z.val i|) →
        (∀ y, F y ≤ ENNReal.ofReal (((W * (k + 1) : ℕ) : ℝ) ^ P) * gibbsWeight q W H y) →
        (∀ y ∈ incrementCube (k + 1) η,
          gibbsWeight q W H y ≤ ENNReal.ofReal (((W * (k + 1) : ℕ) : ℝ) ^ P) * F y) →
        (∫⁻ y in {y : RingIncrements (k + 1) | ∃ a b,
            logMassScaleWithQuadratic 1 C W (k + 1) < ringLogMassDiff y a b}, F y ∂pinnedIncrementMeasure k) ≤
          ENNReal.ofReal (((W * (k + 1) : ℕ) : ℝ) ^ (-E)) * ∫⁻ y, F y ∂pinnedIncrementMeasure k := by
  obtain ⟨B, hB, hError⟩ := exists_periodicScore_quadratic_error
  let D := E + 2 * P + 4
  have hD : 0 < D := by unfold D; positivity
  let K := 1000 * (2 * L + Real.sqrt (28 * D)) / δ
  let C := 2 * (B * K ^ 2 + L + Real.sqrt (28 * D)) / (2 * δ / 9)
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨W₀, hw₀, hgap₀, hsmall⟩ :=
    eventually_gibbsIncrementRadius_small hδ hL hD.le (lt_min hη zero_lt_one)
  refine ⟨C, W₀, hC, ?_⟩
  intro W k hW₀ hk hkW q hq hqδ H F hH hF hLip hFG hGF
  let N : ℝ := (W * (k + 1) : ℕ)
  let u := D * Real.log N
  let G := gibbsWeight q W H
  let ν := pinnedIncrementMeasure k
  let a := ENNReal.ofReal (N ^ P)
  let c := (2 * ((k + 1 : ℕ) : ℝ≥0∞)) * ENNReal.ofReal (2 * Real.exp (-u))
  let R := gibbsIncrementRadius δ W L u
  have hk₀ : 0 < k + 1 := by omega
  have hw : 4 ≤ W := hw₀.trans hW₀
  have hw₁ : 1 ≤ W := by omega
  have hW : (0 : ℝ) < W := Nat.cast_pos.mpr (by omega)
  have hg : L < (W : ℝ) / 2 := hgap₀.trans_le (by gcongr)
  have hlog : 1 ≤ Real.log N := one_le_log_matrixSize hw hk₀
  have hu : 0 ≤ u := mul_nonneg hD.le (zero_le_one.trans hlog)
  have hR₀ : 0 ≤ R := by unfold R gibbsIncrementRadius; positivity
  have hR := hsmall W (k + 1) hW₀ hk₀ hkW
  have hR₁ : R ≤ 1 := hR.trans (min_le_right _ _)
  have hRη : R ≤ η := hR.trans (min_le_left _ _)
  have hsmall' : 2 * (2 * L / W + Real.sqrt (28 * u / W)) ≤ 1 / 4 := by
    have h := (div_le_iff₀ hδ).1 hR₁
    change 1000 * (2 * L / W + Real.sqrt (28 * u / W)) ≤ 1 * δ at h
    linarith only [h, hδ₁]
  have hq₁ : q ≤ 1 := by linarith
  have hexit : (∫⁻ y in (incrementCube (k + 1) η)ᶜ, G y ∂ν) ≤
      ((k + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-u)) * ∫⁻ y, G y ∂ν := by
    refine (lintegral_mono_set ?_).trans
      (gibbs_increment_maxTail_le hδ hq hqδ hW hL (by omega) ν hH hLip hu hsmall')
    intro y hy
    change ¬ ∀ i, |y.val i| ≤ η at hy
    push Not at hy
    obtain ⟨i, hi⟩ := hy
    exact ⟨i, hRη.trans_lt hi⟩
  have hN : 4 ≤ N := by
    unfold N
    exact_mod_cast hw.trans (Nat.le_mul_of_pos_right W hk₀)
  have hkN : ((k + 1 : ℕ) : ℝ) ≤ N := by
    unfold N
    exact_mod_cast Nat.le_mul_of_pos_left (k + 1) (by omega : 0 < W)
  have hcoef : ((k + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-u)) ≤ (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_natCast (k + 1)]
    exact gibbsComparison_exit_factor_le_half hN (by positivity) hkN (by dsimp [D]; linarith)
  have hout : (∫⁻ y in (incrementCube (k + 1) η)ᶜ, G y ∂ν) ≤
      (2 : ℝ≥0∞)⁻¹ * ∫⁻ y, G y ∂ν :=
    hexit.trans (mul_le_mul_of_nonneg_right hcoef zero_le)
  have htail := gibbs_logMassRange_tail_le hq hδ hδ₁ hqδ hW hL hB.le hu (by omega : 2 ≤ k + 1) hsmall'
    (fun y hy ↦ hError q R hq hq₁ hR₀ hR₁ y.val hy)
    (gibbsBondSumBound_logMassScale hδ hB.le hL hD.le hw₁ hlog) ν hH hLip
  have hfin : (∫⁻ y, G y ∂ν) ≠ ∞ := gibbsWeight_lintegral_ne_top k hq hq₁ hW.le hg hH hLip
  refine (lintegral_tail_le_of_local_comparison ν hF (measurable_gibbsWeight q W hH)
    (measurableSet_incrementCube _ _) hFG hGF hfin hout htail).trans ?_
  apply mul_le_mul_of_nonneg_right _ zero_le
  change 2 * a * a * c ≤ _
  unfold c a
  rw [← ENNReal.ofReal_natCast (k + 1)]
  exact gibbsComparison_factor_le hN (by positivity) hkN rfl

end NHBandPoisson
