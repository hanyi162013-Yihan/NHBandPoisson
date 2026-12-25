module

public import NHBandPoisson.WeightedSphericalEntropyLimit
public import NHBandPoisson.EigenlineSitePowerMomentLimit
public import NHBandPoisson.BulkBlockMassEntropy

/-! Whole-eigenline entropy splits into the block-mass entropy and
a mass-weighted sum of within-block entropies. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace NHBandPoisson

theorem negMulLog_mul (a b : ℝ) :
    Real.negMulLog (a * b) = b * Real.negMulLog a + a * Real.negMulLog b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  unfold Real.negMulLog
  rw [Real.log_mul ha hb]
  ring

theorem entropyDeficit_block_decomposition {W L : ℕ} (hW : 0 < W) (hL : 0 < L)
    (m : Fin L → ℝ) (u : Fin L → Fin W → ℝ)
    (hm : ∑ b, m b = 1) (hu : ∀ b, ∑ j, u b j = 1) :
    Real.log (((W * L : ℕ) : ℝ)) - (∑ b, ∑ j, Real.negMulLog (m b * u b j)) =
      sphericalEntropyDeficit m + ∑ b, m b * sphericalEntropyDeficit (u b) := by
  have hWr : (W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  have hLr : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hBlock b : (∑ j, Real.negMulLog (m b * u b j)) =
      Real.negMulLog (m b) + m b * ∑ j, Real.negMulLog (u b j) := by
    simp only [negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hu, one_mul]
  have hD : (∑ b, m b * sphericalEntropyDeficit (u b)) =
      Real.log W - ∑ b, m b * ∑ j, Real.negMulLog (u b j) := by
    simp_rw [sphericalEntropyDeficit_eq_log_sub_entropy hW (u _) (hu _), mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hm, one_mul]
  simp only [hBlock, Nat.cast_mul, Real.log_mul hWr hLr, sphericalEntropyDeficit_eq_log_sub_entropy hL m hm,
    hD, Finset.sum_add_distrib]
  ring

variable {W L : ℕ}

def markedSiteEntropyDeficit (P : BandMatrix W L) : ℝ :=
  Real.log (((W * L : ℕ) : ℝ)) - ∑ x : Site W L, Real.negMulLog (P x x).re

theorem continuous_markedSiteEntropyDeficit :
    Continuous (markedSiteEntropyDeficit (W := W) (L := L)) := by
  unfold markedSiteEntropyDeficit
  apply continuous_const.sub
  apply continuous_finsetSum
  intro x _
  exact Real.continuous_negMulLog.comp
    (Complex.continuous_re.comp ((continuous_apply x).comp (continuous_apply x)))

theorem sum_eigenlineCoordinateShares_lineProjector {v : BandVector W L}
    (b : Fin L) (hMass : blockMass v b ≠ 0) :
    (∑ j, eigenlineCoordinateShares (lineProjector v) b j) = 1 := by
  simp only [eigenlineCoordinateShares, lineProjector_apply_diag, markedBlockMass_lineProjector, ← Finset.sum_div]
  exact div_self hMass

theorem markedSiteEntropyDeficit_lineProjector_eq_decomposition (hW : 0 < W) (hL : 0 < L)
    {v : BandVector W L} (hv : totalMass v = 1) (hMass : ∀ b, blockMass v b ≠ 0) :
    markedSiteEntropyDeficit (lineProjector v) = blockMassEntropyDeficit v +
      ∑ b, blockMass v b * sphericalEntropyDeficit (eigenlineCoordinateShares (lineProjector v) b) := by
  let u := eigenlineCoordinateShares (lineProjector v)
  have hShare (b : Fin L) (j : Fin W) : blockMass v b * u b j = (lineProjector v (b, j) (b, j)).re := by
    unfold u eigenlineCoordinateShares
    rw [markedBlockMass_lineProjector, mul_div_cancel₀ _ (hMass b)]
  have hSplit := entropyDeficit_block_decomposition hW hL (blockMass v) u hv
    (fun b ↦ sum_eigenlineCoordinateShares_lineProjector b (hMass b))
  unfold markedSiteEntropyDeficit
  rw [Fintype.sum_prod_type]
  simp only [← hShare]
  exact hSplit

def centeredMarkedSiteEntropyFluctuation (n : ℕ) (P : BandMatrix (n + 1) L) : ℝ :=
  weightedProductSum (unitBlockPowerWeights 1 (markedBlockMass P))
    (centeredSphericalEntropyFluctuation n) (eigenlineCoordinateShares P)

theorem measurable_centeredMarkedSiteEntropyFluctuation (n : ℕ) :
    Measurable (centeredMarkedSiteEntropyFluctuation (L := L) n) := by
  unfold centeredMarkedSiteEntropyFluctuation weightedProductSum
  have hM : Measurable (markedBlockMass (W := n + 1) (ℓ := L)) := Measurable.of_eval
    fun b ↦ (continuous_markedBlockMass b).measurable
  refine Finset.measurable_fun_sum _ fun b _ ↦ ?_
  exact ((measurable_pi_apply b).comp ((measurable_unitBlockPowerWeights 1).comp hM)).mul
    ((continuous_centeredSphericalEntropyFluctuation n).measurable.comp
      ((measurable_pi_apply b).comp measurable_eigenlineCoordinateShares))

theorem sqrtDimension_siteEntropyDeficit_sub_center (n : ℕ) (hL : 0 < L)
    {v : BandVector (n + 1) L} (hv : totalMass v = 1) (hMass : ∀ b, blockMass v b ≠ 0) :
    Real.sqrt ((((n + 1) * L : ℕ) : ℝ)) *
      (markedSiteEntropyDeficit (lineProjector v) - blockMassEntropyDeficit v -
        sphericalEntropyDeficitMean n) =
    Real.sqrt ((L : ℝ) * ∑ b, blockMass v b ^ 2) * centeredMarkedSiteEntropyFluctuation n (lineProjector v) := by
  let w := (((n + 1 : ℕ) : ℝ))
  let m := blockMass v
  let c := sphericalEntropyDeficitMean n
  let f b := sphericalEntropyDeficit (eigenlineCoordinateShares (lineProjector v) b)
  let R := Real.sqrt (∑ b, m b ^ 2)
  let b₀ : Fin L := ⟨0, hL⟩
  have hR : R ≠ 0 := (Real.sqrt_pos.mpr
    ((sq_pos_of_ne_zero (hMass b₀)).trans_le
      (Finset.single_le_sum (f := fun b ↦ m b ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b₀)))).ne'
  have hCenter : centeredMarkedSiteEntropyFluctuation n (lineProjector v) =
      Real.sqrt w * ((∑ b, m b * f b) - c) / R := by
    unfold centeredMarkedSiteEntropyFluctuation weightedProductSum unitBlockPowerWeights
    simp only [markedBlockMass_lineProjector, pow_one, centeredSphericalEntropyFluctuation]
    change (∑ b, (m b / R) * (Real.sqrt w * (f b - c))) =
      Real.sqrt w * ((∑ b, m b * f b) - c) / R
    have hm (b : Fin L) : m b / R * (Real.sqrt w * (f b - c)) =
        Real.sqrt w / R * (m b * f b - m b * c) := by ring
    simp only [hm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, show (∑ b, m b) = 1 from hv,
      one_mul]
    ring
  rw [markedSiteEntropyDeficit_lineProjector_eq_decomposition (Nat.succ_pos n) hL hv hMass, hCenter,
    Nat.cast_mul, Real.sqrt_mul (by positivity), Real.sqrt_mul (Nat.cast_nonneg L)]
  change (Real.sqrt w * Real.sqrt (L : ℝ)) *
      ((blockMassEntropyDeficit v + ∑ b, m b * f b) - blockMassEntropyDeficit v - c) =
    (Real.sqrt (L : ℝ) * R) * (Real.sqrt w * ((∑ b, m b * f b) - c) / R)
  field_simp
  ring

end NHBandPoisson
