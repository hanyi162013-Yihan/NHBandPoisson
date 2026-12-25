module

public import NHBandPoisson.FlatProfilePowerCovariance

/-! The exact-centered statistic at the square root of the total
matrix dimension is the unit-weight statistic times a profile factor. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

variable {W L : ℕ} {I : Type*}

def dimensionNormalizedMarkedSitePowerMoment (k : ℕ) (P : BandMatrix W L) : ℝ :=
  ((((W * L : ℕ) : ℝ) ^ k) / ((W * L : ℕ) : ℝ)) * ∑ x : Site W L, (P x x).re ^ k

theorem dimensionNormalizedMarkedSitePowerMoment_lineProjector (k : ℕ) (v : BandVector W L) :
    dimensionNormalizedMarkedSitePowerMoment k (lineProjector v) =
      (∑ x : Site W L, (((W * L : ℕ) : ℝ) * ‖v x‖ ^ 2) ^ k) / ((W * L : ℕ) : ℝ) := by
  unfold dimensionNormalizedMarkedSitePowerMoment
  simp_rw [lineProjector_apply_diag, mul_pow, ← Finset.mul_sum]
  ring

theorem measurable_dimensionNormalizedMarkedSitePowerMoment (k : ℕ) :
    Measurable (dimensionNormalizedMarkedSitePowerMoment (W := W) (L := L) k) :=
  (Finset.measurable_fun_sum _ fun x _ ↦
    (Complex.continuous_re.measurable.comp (continuous_id.matrix_elem x x).measurable).pow_const k).const_mul _

def dimensionScaledSitePowerMomentFluctuation (p : I → ℕ) (n : ℕ) (P : BandMatrix (n + 1) L) :
    EuclideanSpace ℝ I :=
  WithLp.toLp 2 (fun i ↦ Real.sqrt ((((n + 1) * L : ℕ) : ℝ)) *
    (dimensionNormalizedMarkedSitePowerMoment (p i) P -
      relativeBlockPowerAverage (p i) (markedBlockMass P) * sphericalPowerMomentMean n (p i)))

theorem measurable_relativeBlockPowerAverage (k : ℕ) :
    Measurable (relativeBlockPowerAverage (L := L) k) := by
  have hP (b : Fin L) : Measurable (fun m : Fin L → ℝ ↦ ((L : ℝ) * m b) ^ k) := by
    have hb : Measurable (fun m : Fin L → ℝ ↦ m b) := measurable_pi_apply b
    exact ((measurable_const (a := (L : ℝ))).mul hb).pow_const k
  exact (Finset.measurable_fun_sum _ fun b _ ↦ hP b).div_const (L : ℝ)

theorem measurable_dimensionScaledSitePowerMomentFluctuation [Fintype I] (p : I → ℕ) (n : ℕ) :
    Measurable (dimensionScaledSitePowerMomentFluctuation (L := L) p n) := by
  apply (PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).measurable.comp
  apply Measurable.of_eval
  intro i
  have hM : Measurable (markedBlockMass (W := n + 1) (ℓ := L)) :=
    Measurable.of_eval fun b ↦ (continuous_markedBlockMass b).measurable
  exact ((measurable_dimensionNormalizedMarkedSitePowerMoment (p i)).sub
    (((measurable_relativeBlockPowerAverage (p i)).comp hM).mul_const _)).const_mul _

theorem relativeBlockPowerAverage_eq_sum (k : ℕ) (m : Fin L → ℝ) :
    relativeBlockPowerAverage k m = ((L : ℝ) ^ k / (L : ℝ)) * ∑ b, m b ^ k := by
  unfold relativeBlockPowerAverage
  simp_rw [mul_pow, ← Finset.mul_sum]
  ring

theorem dimensionNormalizedMarkedSitePowerMoment_eq_relative (n k : ℕ) (P : BandMatrix (n + 1) L)
    (hM : ∀ b, markedBlockMass P b ≠ 0) (hS : (∑ b, markedBlockMass P b ^ k) ≠ 0) :
    dimensionNormalizedMarkedSitePowerMoment k P =
      relativeBlockPowerAverage k (markedBlockMass P) *
        sitePowerMomentFromShares k (markedBlockMass P) (eigenlineCoordinateShares P) := by
  rw [sitePowerMomentFromShares_eq_site_sum n k, relativeBlockPowerAverage_eq_sum]
  have hShare (b : Fin L) (j : Fin (n + 1)) :
      markedBlockMass P b * eigenlineCoordinateShares P b j = (P (b, j) (b, j)).re := by
    exact mul_div_cancel₀ _ (hM b)
  have hNum : (∑ b : Fin L, ∑ j : Fin (n + 1),
      (markedBlockMass P b * eigenlineCoordinateShares P b j) ^ k) =
      ∑ x : Site (n + 1) L, (P x x).re ^ k := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun j _ ↦
      congrArg (fun x : ℝ ↦ x ^ k) (hShare b j)
  rw [hNum, dimensionNormalizedMarkedSitePowerMoment, Nat.cast_mul, mul_pow, ← div_mul_div_comm]
  field_simp

theorem sqrt_relativeBlockPowerAverage_even (k : ℕ) (m : Fin L → ℝ) :
    Real.sqrt (relativeBlockPowerAverage (2 * k) m) =
      ((L : ℝ) ^ k / Real.sqrt (L : ℝ)) * Real.sqrt (∑ b, (m b ^ k) ^ 2) := by
  let S := ∑ b, (m b ^ k) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hEq : relativeBlockPowerAverage (2 * k) m = ((L : ℝ) ^ k) ^ 2 * S / (L : ℝ) := by
    rw [relativeBlockPowerAverage_eq_sum, Nat.mul_comm 2 k, pow_mul]
    simp_rw [pow_mul]
    change (((L : ℝ) ^ k) ^ 2 / (L : ℝ)) * S = _
    ring
  rw [hEq, Real.sqrt_div (mul_nonneg (sq_nonneg _) hS),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  ring

theorem dimensionScaledSitePowerMomentFluctuation_apply (p : I → ℕ) (n : ℕ)
    (P : BandMatrix (n + 1) L) (hL : 0 < L) (hM : ∀ b, 0 < markedBlockMass P b) (i : I) :
    (dimensionScaledSitePowerMomentFluctuation p n P) i =
      Real.sqrt (relativeBlockPowerAverage (2 * p i) (markedBlockMass P)) *
        (markedSitePowerMomentVector p n P) i := by
  let k := p i
  let m := markedBlockMass P
  let T := ∑ b, m b ^ k
  let S := ∑ b, (m b ^ k) ^ 2
  let R := Real.sqrt S
  let w := (((n + 1 : ℕ) : ℝ))
  let l := (L : ℝ)
  let b : Fin L := ⟨0, hL⟩
  have hT : 0 < T := (pow_pos (hM b) k).trans_le
    (Finset.single_le_sum (fun b _ ↦ pow_nonneg (hM b).le _) (Finset.mem_univ b))
  have hS : 0 < S := (sq_pos_of_pos (pow_pos (hM b) k)).trans_le
    (Finset.single_le_sum (fun b _ ↦ sq_nonneg (m b ^ k)) (Finset.mem_univ b))
  have hR : 0 < R := Real.sqrt_pos.mpr hS
  have hl : 0 < l := by dsimp [l]; exact_mod_cast hL
  have hw : 0 < w := by dsimp [w]; positivity
  let d := sitePowerMomentFromShares k m (eigenlineCoordinateShares P) - sphericalPowerMomentMean n k
  change Real.sqrt ((((n + 1) * L : ℕ) : ℝ)) *
    (dimensionNormalizedMarkedSitePowerMoment k P - relativeBlockPowerAverage k m * sphericalPowerMomentMean n k) =
      Real.sqrt (relativeBlockPowerAverage (2 * k) m) *
        (centeredSitePowerMomentVector p n m (eigenlineCoordinateShares P)) i
  rw [dimensionNormalizedMarkedSitePowerMoment_eq_relative n k P (fun b ↦ (hM b).ne') hT.ne',
    ← mul_sub, centeredSitePowerMomentVector_apply p n m i hT.ne',
    sqrt_relativeBlockPowerAverage_even, relativeBlockPowerAverage_eq_sum, Nat.cast_mul]
  change Real.sqrt (w * l) * ((l ^ k / l) * T * d) =
    ((l ^ k / Real.sqrt l) * R) * (Real.sqrt w * (T / R) * d)
  rw [Real.sqrt_mul hw.le]
  have hLS : Real.sqrt l ≠ 0 := (Real.sqrt_pos.mpr hl).ne'
  field_simp
  rw [Real.sq_sqrt hl.le]

end NHBandPoisson
