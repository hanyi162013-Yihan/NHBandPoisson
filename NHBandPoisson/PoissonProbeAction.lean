module

public import NHBandPoisson.PoissonProbePoles
public import NHBandPoisson.CircularGaussianMoments

/-! Section 7.2, Step 2. Estimate the denominator at the marked root
by a quadratic majorant using one independent Gaussian action. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal Matrix NNReal

namespace NHBandPoisson

variable {W n : ℕ}

def poissonProbeCoefficients (i : Site W n) (X : BandMatrix W n) (z : ℂ) (j : OpenRowColumns i) :=
  pinnedRowCandidate X z i j.val

def poissonProbeVariance (i : Site W n) (X : BandMatrix W n) (z : ℂ) :=
  gaussianRowSpectralVariance ((6 * (W : ℝ≥0))⁻¹) X z i
    (Function.Embedding.subtype (fun j ↦ OpenAdjacent i.1 j.1))

theorem poissonProbeVariance_pos (hW : 0 < W) (i : Site W n) (X : BandMatrix W n) (z : ℂ) :
    0 < poissonProbeVariance i X z := by
  unfold poissonProbeVariance gaussianRowSpectralVariance
  apply mul_pos (by norm_num)
  apply NNReal.coe_pos.mpr
  apply gaussianRowActionVariance_pos (by positivity)
  exact ⟨⟨i,Or.inl rfl⟩,by simp [pinnedRowCandidate_at_pin]⟩

theorem poissonProbeAction_eq (i : Site W n) (X : BandMatrix W n) (z : ℂ)
    (hz : X.charpoly.IsRoot z) (hm : (principalMinor (shiftedBandMatrix X z) i).det ≠ 0)
    (b : OpenRowColumns i → ℂ) :
    poissonReplacementAction X i (poissonProbeRow i b) z = spectralResidueProjector X z i i *
      (z - gaussianRowAction (poissonProbeCoefficients i X z) b) := by
  let P := spectralResidueProjector X z
  have hz' : (z • (1 : BandMatrix W n)) i = z • Pi.single i 1 := by
    ext j
    simp [Matrix.one_apply,Pi.single_apply,eq_comm]
  have he : (poissonProbeRow i b ᵥ* P) i =
      P i i * gaussianRowAction (poissonProbeCoefficients i X z) b := by
    unfold poissonProbeRow embeddedGaussianRow
    rw [Matrix.vecMul_apply_eq_sum]
    simp only [Finset.sum_apply,Finset.sum_mul]
    rw [Finset.sum_comm,gaussianRowAction,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single j.val]
    · simp only [Pi.smul_apply,Function.Embedding.subtype_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
      unfold P poissonProbeCoefficients
      rw [spectralResidueProjector_entry_eq_pinnedColumn X hz i j.val i hm]
      ring
    · intro k _ hk
      simp [hk]
    · simp
  unfold poissonReplacementAction
  rw [hz',Matrix.sub_vecMul,Pi.sub_apply,Matrix.smul_vecMul,Matrix.single_one_vecMul,Pi.smul_apply]
  rw [he,smul_eq_mul,mul_sub,mul_comm z]
  rfl

def poissonActionCharge (i : Site W n) (A : ℝ) (q : ℂ × BandMatrix W n) (b : OpenRowColumns i → ℂ) :=
  ENNReal.ofReal (2 / (A ^ 2 * poissonProbeVariance i q.2 q.1)) *
    (ENNReal.ofReal (‖q.1‖ ^ 2) +
      ENNReal.ofReal (‖gaussianRowAction (poissonProbeCoefficients i q.2 q.1) b‖ ^ 2))

theorem poissonActionCharge_ge_one (hW : 0 < W) {A : ℝ} (hA : 0 < A)
    (p : OpenSpectralSample W n) (i : Site W n) (b : OpenRowColumns i → ℂ)
    (hm : (principalMinor (shiftedBandMatrix p.1 (orderedEigenvalues p.1 p.2)) i).det ≠ 0)
    (hbad : A * Real.sqrt (poissonSampleMark p i) <
      ‖poissonReplacementAction p.1 i (poissonProbeRow i b) (orderedEigenvalues p.1 p.2)‖) :
    1 ≤ poissonActionCharge i A (orderedEigenvalues p.1 p.2,p.1) b := by
  let X := p.1
  let z := orderedEigenvalues p.1 p.2
  let v := poissonProbeVariance i X z
  let g := gaussianRowAction (poissonProbeCoefficients i X z) b
  let d := spectralResidueProjector X z i i
  have hv : 0 < v := poissonProbeVariance_pos hW i X z
  have hm' : poissonSampleMark p i = ‖d‖ ^ 2 * v := by
    unfold poissonSampleMark poissonOpenMark gaussianRowSpectralMark
    rw [pinDiagonalResidueWeight_eq_projector,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)]
    exact congrArg (‖d‖ ^ 2 * ·) (ENNReal.toReal_ofReal hv.le)
  rw [poissonProbeAction_eq _ _ _ (orderedEigenvalues_isRoot _ _) hm,norm_mul,hm'] at hbad
  have hsq := pow_lt_pow_left₀ hbad (by positivity) (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)] at hsq
  have hlow : A ^ 2 * v < ‖z - g‖ ^ 2 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg ‖d‖)
    exact (show ‖d‖ ^ 2 * (A ^ 2 * v) = A ^ 2 * (‖d‖ ^ 2 * v) by ring).trans_lt hsq
  have hu : ‖z - g‖ ^ 2 ≤ 2 * (‖z‖ ^ 2 + ‖g‖ ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le z g) 2).trans
      (by nlinarith [sq_nonneg (‖z‖ - ‖g‖)])
  change 1 ≤ ENNReal.ofReal (2 / (A ^ 2 * v)) *
    (ENNReal.ofReal (‖z‖ ^ 2) + ENNReal.ofReal (‖g‖ ^ 2))
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [div_mul_eq_mul_div,one_le_div (by positivity)]
  exact hlow.le.trans hu

end NHBandPoisson
