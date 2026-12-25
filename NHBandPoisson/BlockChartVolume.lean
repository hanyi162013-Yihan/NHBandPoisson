module

public import NHBandPoisson.WeightedMassVolume
public import NHBandPoisson.ProjectiveChart
public import NHBandPoisson.DiagonalDensity

public import NHBandPoisson.DependentRowProduct

/-! Separate the pinned coordinate, its block, and the other blocks in Lebesgue measure. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure
open scoped BigOperators ENNReal

namespace NHBandPoisson

private theorem measurePreserving_curry_volume {I J E : Type*}
    [Fintype I] [Fintype J] [MeasureSpace E] [SigmaFinite (volume : Measure E)] :
    MeasurePreserving (MeasurableEquiv.curry I J E) volume volume :=
  measurePreserving_curry_const volume

/-- Chart coordinates consisting of the spectral variable, the free coordinates
of the pinned block, and the remaining whole blocks. -/
noncomputable def separatedBlockChartWidth (n k : ℕ) :
    BandVector (n + 1) (k + 1) ≃ᵐ (ℂ × (Fin n → ℂ)) × (Fin k → Fin (n + 1) → ℂ) :=
  (MeasurableEquiv.curry (Fin (k + 1)) (Fin (n + 1)) ℂ).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Fin (n + 1) → ℂ) 0).trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) 0).prodCongr (MeasurableEquiv.refl _)))

theorem measurePreserving_separatedBlockChartWidth (n k : ℕ) :
    MeasurePreserving (separatedBlockChartWidth n k) volume volume := by
  let e := MeasurableEquiv.curry (Fin (k + 1)) (Fin (n + 1)) ℂ
  let out := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Fin (n + 1) → ℂ) 0
  let inn := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) 0
  have he : MeasurePreserving e volume volume := measurePreserving_curry_volume
  have hOut : MeasurePreserving out volume volume :=
    volume_preserving_piFinSuccAbove _ _
  have hInn : MeasurePreserving inn volume volume :=
    volume_preserving_piFinSuccAbove _ _
  exact ((hInn.prod (MeasurePreserving.id _)).comp hOut).comp he

/-- The separated chart for widths at least two. -/
noncomputable def separatedBlockChart (n k : ℕ) :
    BandVector (n + 2) (k + 1) ≃ᵐ (ℂ × (Fin (n + 1) → ℂ)) × (Fin k → Fin (n + 2) → ℂ) :=
  separatedBlockChartWidth (n + 1) k

theorem measurePreserving_separatedBlockChart (n k : ℕ) :
    MeasurePreserving (separatedBlockChart n k) volume volume :=
  measurePreserving_separatedBlockChartWidth (n + 1) k

/-- The block-mass vector in log coordinates with the initial block pinned. -/
noncomputable def logMassProfile {W k : ℕ} (v : BandVector W (k + 1)) : Fin k → ℝ :=
  fun b ↦ Real.log (blockMass v b.succ) - Real.log (blockMass v 0)

private theorem massAtPin_separatedBlockChartWidth (n k : ℕ)
    (x : BandVector (n + 1) (k + 1)) :
    blockMass (pinnedVector (0, 0) x) 0 =
      1 + directionLengthSq ((separatedBlockChartWidth n k x).1.2) := by
  unfold blockMass directionLengthSq
  rw [Fin.sum_univ_succ]
  simp only [pinnedVector_at_pin, norm_one, one_pow]
  rfl

private theorem massAwayFromPin_separatedBlockChartWidth (n k : ℕ)
    (x : BandVector (n + 1) (k + 1)) (b : Fin k) :
    blockMass (pinnedVector (0, 0) x) b.succ =
      directionLengthSq ((separatedBlockChartWidth n k x).2 b) := by
  unfold blockMass directionLengthSq
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change ‖pinnedVector (0, 0) x (b.succ, a)‖ ^ 2 = ‖x (b.succ, a)‖ ^ 2
  have hne : (b.succ, a) ≠ (0, 0) :=
    fun h ↦ Fin.succ_ne_zero b (congrArg Prod.fst h)
  simp [pinnedVector, hne]

private theorem pi_const_smul_volume (k : ℕ) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    Measure.pi (fun _ : Fin k ↦ c • (volume : Measure ℝ)) =
      c ^ k • (volume : Measure (Fin k → ℝ)) := by
  have hfin : SigmaFinite (c • (volume : Measure ℝ)) := by
    rw [← withDensity_const]
    exact SigmaFinite.withDensity_of_ne_top' (fun _ ↦ hc)
  apply Measure.pi_eq
  intro S hS
  rw [Measure.smul_apply, smul_eq_mul, volume_pi, Measure.pi_pi]
  simp only [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

private theorem lintegral_unpinnedBlocks_massProfile (n k : ℕ) {m : ℝ} (hm : 0 < m)
    {F : (Fin k → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ v : Fin k → Fin (n + 1) → ℂ,
      (∏ b, (ENNReal.ofReal (directionLengthSq (v b) ^ (n + 1)))⁻¹) *
        F (fun b ↦ Real.log (directionLengthSq (v b)) - Real.log m)) =
      (complexBlockMassConstant n) ^ k * ∫⁻ y : Fin k → ℝ, F y := by
  let d (x : Fin (n + 1) → ℂ) := (ENNReal.ofReal (directionLengthSq x ^ (n + 1)))⁻¹
  let h (x : Fin (n + 1) → ℂ) := Real.log (directionLengthSq x) - Real.log m
  let H (v : Fin k → Fin (n + 1) → ℂ) := fun b ↦ h (v b)
  let ν := weightedBlockVolume n
  have hd : Measurable d := (ENNReal.measurable_ofReal.comp (continuous_directionLengthSq.pow _).measurable).inv
  have hh : Measurable h := (Real.measurable_log.comp continuous_directionLengthSq.measurable).sub_const _
  have hH : Measurable H := .of_eval fun b ↦ hh.comp (measurable_pi_apply b)
  have hprod : Measurable (fun v : Fin k → Fin (n + 1) → ℂ ↦ ∏ b, d (v b)) :=
    Finset.measurable_fun_prod _ fun b _ ↦ hd.comp (measurable_pi_apply b)
  have hfun : Measurable (fun v : Fin k → Fin (n + 1) → ℂ ↦ F (H v)) := hF.comp hH
  have hcomp (b : Fin k) : SigmaFinite ((volume : Measure (Fin (n + 1) → ℂ)).withDensity d) :=
    inferInstanceAs (SigmaFinite ν)
  have hpi := pi_eq_withDensity_prod_of_sigmaFinite (fun _ : Fin k ↦ d) (fun _ ↦ hd) hcomp
  have hmap : ν.map h = complexBlockMassConstant n • (volume : Measure ℝ) :=
    map_weightedBlockVolume_logRatio n hm
  have hSig : SigmaFinite (ν.map h) := by
    rw [hmap, ← withDensity_const]
    exact SigmaFinite.withDensity_of_ne_top' (fun _ ↦ complexBlockMassConstant_ne_top n)
  have hPiMap := Measure.pi_map_pi (μ := fun _ : Fin k ↦ ν) (f := fun _ ↦ h)
    (hμ := fun _ ↦ hSig) (fun _ ↦ hh.aemeasurable)
  change (∫⁻ v : Fin k → Fin (n + 1) → ℂ, (∏ b, d (v b)) * F (H v)) = _
  have hvol := (lintegral_withDensity_eq_lintegral_mul
    (volume : Measure (Fin k → Fin (n + 1) → ℂ)) hprod hfun).symm
  change (∫⁻ v, (∏ b, d (v b)) * F (H v)) = _ at hvol
  rw [hvol, ← hpi]
  change (∫⁻ v, F (H v) ∂Measure.pi (fun _ : Fin k ↦ ν)) = _
  rw [← lintegral_map hF hH, hPiMap]
  simp_rw [hmap, pi_const_smul_volume k (complexBlockMassConstant_ne_top n),
    lintegral_smul_measure, smul_eq_mul]

/-- Constant Jacobian from the angular coordinates and the free radial scale
of the pinned block. -/
noncomputable def pinnedChartMassConstant (n k : ℕ) : ℝ≥0∞ :=
  (complexBlockMassConstant (n + 1)) ^ k *
    (complexBlockMassConstant n * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹)

theorem pinnedChartMassConstant_ne_zero (n k : ℕ) : pinnedChartMassConstant n k ≠ 0 := by
  unfold pinnedChartMassConstant
  exact mul_ne_zero (pow_ne_zero _ (complexBlockMassConstant_ne_zero _))
    (mul_ne_zero (complexBlockMassConstant_ne_zero _) (by simp))

theorem pinnedChartMassConstant_ne_top (n k : ℕ) : pinnedChartMassConstant n k ≠ ∞ := by
  unfold pinnedChartMassConstant
  have hn : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (complexBlockMassConstant_ne_top _))
    (ENNReal.mul_ne_top (complexBlockMassConstant_ne_top _) (ENNReal.inv_ne_top.2 hn))

/-- The radial mass of the pinned block, including the width-one case. -/
noncomputable def pinnedBlockMassConstantWidth : ℕ → ℝ≥0∞
  | 0 => 1
  | n + 1 => complexBlockMassConstant n * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹

/-- The volume constant with width indexed as `n+1`. -/
noncomputable def pinnedChartMassConstantWidth (n k : ℕ) : ℝ≥0∞ :=
  (complexBlockMassConstant n) ^ k * pinnedBlockMassConstantWidth n

theorem pinnedChartMassConstantWidth_ne_zero (n k : ℕ) : pinnedChartMassConstantWidth n k ≠ 0 := by
  cases n with
  | zero => simpa [pinnedChartMassConstantWidth, pinnedBlockMassConstantWidth] using
      pow_ne_zero k (complexBlockMassConstant_ne_zero 0)
  | succ n => exact pinnedChartMassConstant_ne_zero n k

theorem pinnedChartMassConstantWidth_ne_top (n k : ℕ) : pinnedChartMassConstantWidth n k ≠ ∞ := by
  cases n with
  | zero => simpa [pinnedChartMassConstantWidth, pinnedBlockMassConstantWidth] using
      ENNReal.pow_ne_top (n := k) (complexBlockMassConstant_ne_top 0)
  | succ n => exact pinnedChartMassConstant_ne_top n k

private theorem lintegral_pinnedBlockMassConstantWidth (n : ℕ) :
    (∫⁻ u : Fin n → ℂ,
      (ENNReal.ofReal ((1 + directionLengthSq u) ^ (n + 1)))⁻¹) = pinnedBlockMassConstantWidth n := by
  cases n with
  | zero =>
    simp [directionLengthSq, pinnedBlockMassConstantWidth, volume_pi]
  | succ n =>
    exact lintegral_weightedPinnedBlockVolume n

/-- Free pinned-block coordinates and full coordinates on the other blocks. -/
abbrev FreeBlockChart (n k : ℕ) := (Fin n → ℂ) × (Fin k → Fin (n + 1) → ℂ)

/-- The relative block masses computed directly in the separated chart. -/
noncomputable def separatedLogMassProfile {n k : ℕ} (p : FreeBlockChart n k) : Fin k → ℝ :=
  fun b ↦ Real.log (directionLengthSq (p.2 b)) - Real.log (1 + directionLengthSq p.1)

theorem measurable_separatedLogMassProfile (n k : ℕ) :
    Measurable (separatedLogMassProfile (n := n) (k := k)) := by
  apply Measurable.of_eval
  intro b
  exact (Real.measurable_log.comp (continuous_directionLengthSq.measurable.comp
    ((measurable_pi_apply b).comp measurable_snd))).sub
    (Real.measurable_log.comp (measurable_const.add
      (continuous_directionLengthSq.measurable.comp measurable_fst)))

/-- The inverse mass powers appearing in the separated Kac--Rice integrand. -/
noncomputable def separatedProfileRadialWeight {n k : ℕ} (p : FreeBlockChart n k) : ℝ≥0∞ :=
  (ENNReal.ofReal ((1 + directionLengthSq p.1) ^ (n + 1)))⁻¹ *
    (∏ b, (ENNReal.ofReal (directionLengthSq (p.2 b) ^ (n + 1)))⁻¹)

theorem measurable_separatedProfileRadialWeight (n k : ℕ) :
    Measurable (separatedProfileRadialWeight (n := n) (k := k)) := by
  unfold separatedProfileRadialWeight
  apply Measurable.mul
  · exact (ENNReal.measurable_ofReal.comp ((measurable_const.add
      (continuous_directionLengthSq.measurable.comp measurable_fst)).pow_const _)).inv
  · exact Finset.measurable_fun_prod _ fun b _ ↦
      (ENNReal.measurable_ofReal.comp ((continuous_directionLengthSq.measurable.comp
        ((measurable_pi_apply b).comp measurable_snd)).pow_const _)).inv

/-- The weighted radial volume at each fixed spectral parameter. -/
theorem lintegral_separatedProfile_radial_volume (n k : ℕ)
    {F : (Fin k → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p : FreeBlockChart n k, separatedProfileRadialWeight p * F (separatedLogMassProfile p)) =
      pinnedChartMassConstantWidth n k * ∫⁻ y, F y := by
  let B := Fin n → ℂ
  let U := Fin k → Fin (n + 1) → ℂ
  let D (u : B) := (ENNReal.ofReal ((1 + directionLengthSq u) ^ (n + 1)))⁻¹
  let D' (v : U) := ∏ b, (ENNReal.ofReal (directionLengthSq (v b) ^ (n + 1)))⁻¹
  have hD' : Measurable D' := Finset.measurable_fun_prod _ fun b _ ↦
    (ENNReal.measurable_ofReal.comp ((continuous_directionLengthSq.measurable.comp
      (measurable_pi_apply b)).pow_const _)).inv
  have hG : Measurable (fun p : FreeBlockChart n k ↦
      separatedProfileRadialWeight p * F (separatedLogMassProfile p)) :=
    (measurable_separatedProfileRadialWeight n k).mul (hF.comp (measurable_separatedLogMassProfile n k))
  change (∫⁻ p : B × U, _ ∂(volume : Measure B).prod (volume : Measure U)) = _
  rw [lintegral_prod _ hG.aemeasurable]
  have hInner (u : B) : (∫⁻ v : U, separatedProfileRadialWeight (u,v) *
      F (separatedLogMassProfile (u,v))) =
      D u * ((complexBlockMassConstant n) ^ k * ∫⁻ y, F y) := by
    have hm : 0 < 1 + directionLengthSq u := by linarith [directionLengthSq_nonneg u]
    have hM : Measurable (fun v : U ↦ separatedLogMassProfile (u, v)) :=
      (measurable_separatedLogMassProfile n k).comp (measurable_const.prodMk measurable_id)
    change (∫⁻ v : U, D u * D' v * F (separatedLogMassProfile (u,v))) = _
    simp_rw [mul_assoc]
    have hI : Measurable (fun v : U ↦ D' v * F (separatedLogMassProfile (u,v))) :=
      hD'.mul (hF.comp hM)
    rw [lintegral_const_mul _ hI]
    congr 1
    exact lintegral_unpinnedBlocks_massProfile n k hm hF
  refine (lintegral_congr hInner).trans ?_
  have hD : Measurable D :=
    (ENNReal.measurable_ofReal.comp ((measurable_const.add
      continuous_directionLengthSq.measurable).pow_const _)).inv
  rw [lintegral_mul_const _ hD]
  change (∫⁻ u, (ENNReal.ofReal ((1 + directionLengthSq u) ^ (n + 1)))⁻¹) * _ = _
  rw [lintegral_pinnedBlockMassConstantWidth, pinnedChartMassConstantWidth]
  ac_rfl

/-- Evaluation of the separated radial coordinates in the original chart. -/
theorem separatedProfileRadialWeight_eq (n k : ℕ) (x : BandVector (n + 1) (k + 1)) :
    separatedProfileRadialWeight ((separatedBlockChartWidth n k x).1.2, (separatedBlockChartWidth n k x).2) =
      ∏ b, (ENNReal.ofReal (blockMass (pinnedVector (0, 0) x) b ^ (n + 1)))⁻¹ := by
  rw [Fin.prod_univ_succ, massAtPin_separatedBlockChartWidth]
  simp_rw [massAwayFromPin_separatedBlockChartWidth]
  rfl

theorem separatedLogMassProfile_eq (n k : ℕ) (x : BandVector (n + 1) (k + 1)) :
    separatedLogMassProfile ((separatedBlockChartWidth n k x).1.2, (separatedBlockChartWidth n k x).2) =
      logMassProfile (pinnedVector (0, 0) x) := by
  funext b
  unfold separatedLogMassProfile logMassProfile
  rw [massAtPin_separatedBlockChartWidth, massAwayFromPin_separatedBlockChartWidth]

/-- The separated chart with the spectral coordinate as the first factor. -/
noncomputable def spectralFreeBlockChart (n k : ℕ) :
    BandVector (n + 1) (k + 1) ≃ᵐ ℂ × FreeBlockChart n k :=
  (separatedBlockChartWidth n k).trans MeasurableEquiv.prodAssoc

theorem measurePreserving_spectralFreeBlockChart (n k : ℕ) :
    MeasurePreserving (spectralFreeBlockChart n k) volume volume :=
  volume_preserving_prodAssoc.comp (measurePreserving_separatedBlockChartWidth n k)

@[simp] theorem spectralFreeBlockChart_fst (n k : ℕ) (x : BandVector (n + 1) (k + 1)) :
    (spectralFreeBlockChart n k x).1 = x (0,0) := rfl

/-- The eigenpair constraint mass powers cancel the radial volume factors.
The remaining profile coordinates have Lebesgue measure. -/
theorem lintegral_pinnedProfile_weighted_volume_width (n k : ℕ)
    {F : ℂ × (Fin k → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x : BandVector (n + 1) (k + 1),
      (∏ b, (ENNReal.ofReal (blockMass (pinnedVector (0, 0) x) b ^ (n + 1)))⁻¹) *
        F (x (0, 0), logMassProfile (pinnedVector (0, 0) x))) =
      pinnedChartMassConstantWidth n k * ∫⁻ z : ℂ, ∫⁻ y : Fin k → ℝ, F (z, y) := by
  let G (p : ℂ × FreeBlockChart n k) :=
    separatedProfileRadialWeight p.2 * F (p.1, separatedLogMassProfile p.2)
  have hG : Measurable G := ((measurable_separatedProfileRadialWeight n k).comp measurable_snd).mul
    (hF.comp (measurable_fst.prodMk ((measurable_separatedLogMassProfile n k).comp measurable_snd)))
  have hg (x : BandVector (n + 1) (k + 1)) :
      G (spectralFreeBlockChart n k x) =
        (∏ b, (ENNReal.ofReal (blockMass (pinnedVector (0, 0) x) b ^ (n + 1)))⁻¹) *
          F (x (0, 0), logMassProfile (pinnedVector (0, 0) x)) := by
    unfold G
    rw [spectralFreeBlockChart_fst]
    let q := ((separatedBlockChartWidth n k x).1.2, (separatedBlockChartWidth n k x).2)
    change separatedProfileRadialWeight q * F (x (0,0), separatedLogMassProfile q) = _
    rw [show separatedProfileRadialWeight q = _ from separatedProfileRadialWeight_eq n k x,
      show separatedLogMassProfile q = _ from separatedLogMassProfile_eq n k x]
  rw [← lintegral_congr hg, (measurePreserving_spectralFreeBlockChart n k).lintegral_comp hG]
  change (∫⁻ p, G p ∂(volume : Measure ℂ).prod (volume : Measure (FreeBlockChart n k))) = _
  rw [lintegral_prod _ hG.aemeasurable]
  have hg' (z : ℂ) : (∫⁻ p, G (z,p)) = pinnedChartMassConstantWidth n k * ∫⁻ y, F (z,y) :=
    lintegral_separatedProfile_radial_volume n k (hF.comp (measurable_const.prodMk measurable_id))
  simp_rw [hg']
  exact lintegral_const_mul _ hF.lintegral_prod_right'

/-- The pinned volume formula for widths at least two. -/
theorem lintegral_pinnedProfile_weighted_volume (n k : ℕ)
    {F : ℂ × (Fin k → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x : BandVector (n + 2) (k + 1),
      (∏ b, (ENNReal.ofReal (blockMass (pinnedVector (0, 0) x) b ^ (n + 2)))⁻¹) *
        F (x (0, 0), logMassProfile (pinnedVector (0, 0) x))) =
      pinnedChartMassConstant n k * ∫⁻ z : ℂ, ∫⁻ y : Fin k → ℝ, F (z, y) :=
  lintegral_pinnedProfile_weighted_volume_width (n + 1) k hF

end NHBandPoisson
