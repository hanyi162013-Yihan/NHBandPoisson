module

public import NHBandPoisson.RevisedOpenProfile
public import NHBandPoisson.ColumnActiveComparison

/-! Exact marked disk integrals and their per-block upper bound. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal Matrix

namespace NHBandPoisson.RevisedOpen

variable {W ℓ : ℕ}

def rowDensity (a : Site W ℓ) :=
  boxRowMarkedDensity (fun p ↦ OpenAdjacent p.1.1 p.2.1) a (fun _ ↦ 1)

theorem measurable_rowDensity (a : Site W ℓ) : Measurable (rowDensity a) :=
  measurable_boxRowMarkedDensity _ _ measurable_const

theorem rowDensity_ne_top (a : Site W ℓ) (w : ℂ) : rowDensity a w ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (poisson_openRow_density_le a w)

theorem disk_density (hW : 0<W) (a : Site W ℓ) (z : ℂ) (r : ℝ) :
    (∫⁻ p in openSpectralDiskEvent z r,ENNReal.ofReal (poissonSampleMark p a)
      ∂openSpectralCountingLaw W ℓ)=∫⁻ w in ball z r,rowDensity a w := by
  let P : BoxEntrySupport W ℓ := fun p ↦ OpenAdjacent p.1.1 p.2.1
  classical
  let H : ℂ × BandMatrix W ℓ → ℝ≥0∞ := (Prod.fst ⁻¹' ball z r).indicator (fun _ ↦ 1)
  have hH : Measurable H := measurable_const.indicator (measurable_fst measurableSet_ball)
  have hm : Measurable (fun p ↦ ENNReal.ofReal (poissonSampleMark p a)) :=
    ENNReal.measurable_ofReal.comp (measurable_poissonSampleMark a)
  rw [lintegral_poissonSampleDisk z r hm]
  refine Eq.trans (b:=∫⁻ A,boxRowMarkedSpectralSum P a H A ∂openMatrixLaw W ℓ) ?_ ?_
  · apply lintegral_congr
    intro A
    unfold boxRowMarkedSpectralSum
    apply Finset.sum_congr rfl
    intro j _
    simp only [H,indicator_apply,openSpectralDiskEvent,mem_ofPred_eq,mem_preimage,
      poissonSampleMark_ofReal,mul_ite,mul_one,mul_zero]
    rfl
  · rw [lintegral_openRowMarkedSpectralSum hW a hH]
    unfold H
    rw [boxRowMarkedDensity_first_indicator,lintegral_indicator measurableSet_ball]
    rfl

theorem block_residue (hW : 0<W) (b : Fin ℓ) :
    ∀ᵐ p ∂openSpectralCountingLaw W ℓ, (∑ j,ENNReal.ofReal (poissonSampleMark p (b,j)))=
      residueWeight (blockNumerator b) (orderedEigenvalues p.1 p.2,p.1) := by
  filter_upwards [ae_all_iff.mpr (fun j : Fin W ↦ mark_residue hW (b,j))] with p hp
  simp_rw [hp]
  simp only [residueWeight,blockNumerator,Finset.sum_div]
  exact (ENNReal.ofReal_sum_of_nonneg fun j _ ↦
    div_nonneg (rowMarkedJacobianNumerator_nonneg _ _ (b,j)) (sq_nonneg _)).symm

theorem blockDisk_kacRice (hW : 0<W) (hℓ : 0<ℓ) (b : Fin ℓ) (z : ℂ) (r : ℝ) :
    cofactorDisk hW hℓ z r (blockNumerator b)=
      ∑ j : Fin W,∫⁻ w in ball z r,rowDensity (b,j) w := by
  have h := lintegral_disk_cofactor hW hℓ z r (continuous_blockNumerator b)
    (block_residue hW b) (measurable_const (a:=(1:ℝ≥0∞)))
  simp only [mul_one] at h
  have hm (j : Fin W) : Measurable (fun p ↦ ENNReal.ofReal (poissonSampleMark p (b,j))) :=
    ENNReal.measurable_ofReal.comp (measurable_poissonSampleMark (b,j))
  rw [lintegral_finsetSum _ fun j _ ↦ hm j] at h
  exact h.symm.trans (Finset.sum_congr rfl fun j _ ↦ disk_density hW (b,j) z r)

theorem blockDisk_cap (hW : 0<W) (hℓ : 0<ℓ) (b : Fin ℓ) (z : ℂ) (r : ℝ) :
    cofactorDisk hW hℓ z r (blockNumerator b) ≤
      W*(ENNReal.ofReal (1/Real.pi)*volume (ball z r)) := by
  rw [blockDisk_kacRice]
  apply le_trans (Finset.sum_le_sum fun j _ ↦ (disk_density hW (b,j) z r).symm.le.trans
    (lintegral_poissonSampleMark_le hW (b,j) z r))
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]

theorem blockDisk_ne_top (hW : 0<W) (hℓ : 0<ℓ) (b : Fin ℓ) (z : ℂ) (r : ℝ) :
    cofactorDisk hW hℓ z r (blockNumerator b) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)) (blockDisk_cap hW hℓ b z r)

def blockMean (hW : 0<W) (hℓ : 0<ℓ) (b : Fin ℓ) (z : ℂ) (r : ℝ) :=
  (cofactorDisk hW hℓ z r (blockNumerator b)).toReal / (((W*ℓ : ℕ):ℝ)*(Real.pi*r^2))

theorem blockMean_cap (hW : 0<W) (hℓ : 0<ℓ) (b : Fin ℓ) (z : ℂ) {r : ℝ} (hr : 0<r) :
    blockMean hW hℓ b z r ≤ (ℓ:ℝ)⁻¹ := by
  have h := blockDisk_cap hW hℓ b z r
  rw [complexVolume_ball_eq_ofReal z hr.le,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)] at h
  have h' := ENNReal.toReal_le_of_le_ofReal (by positivity) h
  unfold blockMean
  rw [Nat.cast_mul]
  refine (div_le_iff₀ (by positivity)).mpr (h'.trans ?_)
  field_simp
  linarith [Real.pi_gt_three]


theorem blockDisk_sum (hW : 0<W) (hℓ : 0<ℓ) (z : ℂ) (r : ℝ) :
    (∑ b,cofactorDisk hW hℓ z r (blockNumerator b))=
      ((W*ℓ:ℕ):ℝ≥0∞)*(∫⁻ w in ball z r,columnOpenMarked W ℓ w) := by
  let N := ((W*ℓ:ℕ):ℝ≥0∞)
  let f (w : ℂ) := ∑ a : Site W ℓ,rowDensity a w
  have hf : Measurable f := Finset.measurable_fun_sum _ fun a _ ↦ measurable_rowDensity a
  have hN : N≠0 := by unfold N; positivity
  simp_rw [blockDisk_kacRice]
  rw [← Fintype.sum_prod_type (fun a : Site W ℓ ↦ ∫⁻ w in ball z r,rowDensity a w)]
  change _=N*(∫⁻ w in ball z r,N⁻¹*f w)
  rw [lintegral_const_mul _ hf,← mul_assoc,ENNReal.mul_inv_cancel hN (ENNReal.natCast_ne_top _),one_mul]
  exact (lintegral_finsetSum _ fun a _ ↦ measurable_rowDensity a).symm

theorem columnOpenMarked_ne_top (hW : 0<W) (hℓ : 0<ℓ) (z : ℂ) :
    columnOpenMarked W ℓ z ≠ ∞ := by
  rw [columnOpenMarked,openMarkedDensity_one_eq_spectralTail hW hℓ]
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by positivity)) ENNReal.ofReal_ne_top

theorem measurable_columnOpenMarked : Measurable (columnOpenMarked W ℓ) :=
  (Finset.measurable_fun_sum _ fun a _ ↦ measurable_rowDensity a).const_mul _

theorem blockMean_sum (hW : 0<W) (hℓ : 0<ℓ) (z : ℂ) (r : ℝ) :
    (∑ b,blockMean hW hℓ b z r)=densityBallMean (fun w ↦ (columnOpenMarked W ℓ w).toReal) z r := by
  unfold blockMean
  rw [← Finset.sum_div,← ENNReal.toReal_sum (fun b _ ↦ blockDisk_ne_top hW hℓ b z r),
    blockDisk_sum,ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ← integral_toReal measurable_columnOpenMarked.aemeasurable
      (ae_of_all _ fun w ↦ (columnOpenMarked_ne_top hW hℓ w).lt_top),densityBallMean,
    mul_div_mul_left _ _ (by positivity)]

end NHBandPoisson.RevisedOpen
