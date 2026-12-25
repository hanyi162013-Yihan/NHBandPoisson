module

public import NHBandPoisson.BandPairBranchArea
public import NHBandPoisson.RowMarkedJacobianNumerator

/-! The Jacobian density for a pair with the first eigenvalue weighted
by an individual Gaussian row mark. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ} {Spt : BandPairSupport ℓ}

noncomputable def bandMarkedPairChartWeight (q : BandPairPivots Spt W)
    (i a : Site W ℓ) (x : BandPairChartCoordinates q) : ℝ≥0∞ :=
  let A := bandPinnedPairMatrix q i x
  let v := pinnedVector i x.1.1
  let w := pinnedVector i x.1.2
  ENNReal.ofReal (rowMarkedJacobianNumerator Spt.adjacent (A-x.1.1 i • 1) a*
    ‖(pinnedResidualJacobianMatrix A i x.1.2).det‖^2 /
      ‖∏ r, bandPairChartDet q v w r‖^2)*bandPairActiveGaussianDensity Spt A

set_option maxHeartbeats 1500000 in
theorem measurable_bandMarkedPairChartWeight (q : BandPairPivots Spt W) (i a : Site W ℓ) :
    Measurable (bandMarkedPairChartWeight q i a) := by
  let X := BandPairChartCoordinates q
  let A := bandPinnedPairMatrix q i
  let Z (x : X) := x.1.1 i
  let V (x : X) := bandPinnedPairVector i x.1
  let S (x : X) := A x-Z x • (1:BandMatrix W ℓ)
  let D (x : X) := ‖∏ r, bandPairChartDet q (V x).1 (V x).2 r‖^2
  let J (x : X) := (pinnedResidualJacobianMatrix (A x) i x.1.2).det
  let N (x : X) := rowMarkedJacobianNumerator Spt.adjacent (S x) a
  have hA : Measurable A := measurable_bandPinnedPairMatrix q i
  have hZ : Measurable Z := (measurable_pi_apply i).comp measurable_fst.fst
  have hV : Measurable V := (continuous_bandPinnedPairVector i).measurable.comp measurable_fst
  have hS : Measurable S := by
    apply Measurable.of_eval
    intro j
    apply Measurable.of_eval
    intro k
    change Measurable (fun x : X ↦ A x j k-Z x*(1:BandMatrix W ℓ) j k)
    exact (hA.eval_matrix (i := j) (j := k)).sub (hZ.mul_const _)
  have hP (r : Site W ℓ) : Measurable (fun x : X ↦ bandPairChartDet q (V x).1 (V x).2 r) := by
    change Measurable ((fun p : BandVector W ℓ × BandVector W ℓ ↦ bandPairChartDet q p.1 p.2 r) ∘ V)
    exact (continuous_bandPairChartDet q r).measurable.comp hV
  have hD : Measurable D :=
    (Finset.measurable_fun_prod _ (fun r _ ↦ hP r)).norm.pow_const (2:ℕ)
  have hJ : Measurable J := by
    let Q (p : BandMatrix W ℓ × BandVector W ℓ) := (pinnedResidualJacobianMatrix p.1 i p.2).det
    let T (x : X) : BandMatrix W ℓ × BandVector W ℓ := (A x,x.1.2)
    have hQ : Measurable Q := (continuous_pinnedResidualJacobianMatrix i).matrix_det.measurable
    have hT : Measurable T := hA.prodMk measurable_fst.snd
    change Measurable (Q ∘ T)
    exact hQ.comp hT
  have hN : Measurable N := by
    change Measurable ((fun M : BandMatrix W ℓ ↦ rowMarkedJacobianNumerator Spt.adjacent M a) ∘ S)
    exact (continuous_rowMarkedJacobianNumerator Spt.adjacent a).measurable.comp hS
  change Measurable (fun x : X ↦ ENNReal.ofReal (N x*‖J x‖^2/D x)*bandPairActiveGaussianDensity Spt (A x))
  exact ((hN.mul (hJ.norm.pow_const (2:ℕ))).div hD).ennreal_ofReal.mul
    ((measurable_bandPairActiveGaussianDensity Spt).comp hA)

set_option maxHeartbeats 1200000 in
theorem bandMarkedPairChartWeight_eq_jacobian (hW : 0<W)
    (q : BandPairPivots Spt W) (i a : Site W ℓ)
    (x : BandPairChartCoordinates q) {j k : PairEigenLabel W ℓ}
    (hx : x∈bandPairSpectralBranch q i j k) :
    let A := bandPinnedPairMatrix q i x
    let e : BandPairActive Spt a ↪ Site W ℓ := Function.Embedding.subtype _
    bandMarkedPairChartWeight q i a x = ENNReal.ofReal |(fderiv ℝ (bandPinnedPairChart q i) x).det| *
      (bandPairActiveGaussianDensity Spt A*gaussianRowSpectralMark W A (x.1.1 i) a e) := by
  intro A e
  let v := pinnedVector i x.1.1
  let w := pinnedVector i x.1.2
  let L := ‖(pinnedResidualJacobianMatrix A i x.1.1).det‖^2
  let R := ‖(pinnedResidualJacobianMatrix A i x.1.2).det‖^2
  let S := ‖∏ r, bandPairChartDet q v w r‖^2
  let N := rowMarkedJacobianNumerator Spt.adjacent (A-x.1.1 i • 1) a
  let M := gaussianRowSpectralMark W A (x.1.1 i) a e
  have hReg : (x.1.1 i,A)∈boxSpectralRegularSet W ℓ := by
    have h := hx.2.1
    rw [hx.2.2.2.1] at h
    exact h
  have hEigen := (bandPairChartMatrix_eigenlines q v w (x.1.1 i) (x.1.2 i) x.2 hx.1.1).1
  have hC : M*ENNReal.ofReal L=ENNReal.ofReal N :=
    gaussianRowSpectralMark_mul_pinnedJacobianSq Spt.adjacent hW A i x.1.1 a hEigen hReg
  have hJac : |(fderiv ℝ (bandPinnedPairChart q i) x).det|=L*R/S :=
    abs_det_fderiv_bandPinnedPairChart q i x hx.1.1
  have hL : 0≤L := sq_nonneg _
  have hR : 0≤R := sq_nonneg _
  have hS : 0<S := sq_pos_of_pos (norm_pos_iff.mpr
    (Finset.prod_ne_zero_iff.mpr (fun r _ ↦ hx.1.1 r)))
  have hN : 0≤N := rowMarkedJacobianNumerator_nonneg _ _ _
  change ENNReal.ofReal (N*R/S)*bandPairActiveGaussianDensity Spt A=
    ENNReal.ofReal |(fderiv ℝ (bandPinnedPairChart q i) x).det| *(bandPairActiveGaussianDensity Spt A*M)
  rw [hJac,ENNReal.ofReal_div_of_pos hS,ENNReal.ofReal_div_of_pos hS,ENNReal.ofReal_mul hN,
    ENNReal.ofReal_mul hL,← hC]
  simp only [div_eq_mul_inv]
  ac_rfl

end NHBandPoisson
