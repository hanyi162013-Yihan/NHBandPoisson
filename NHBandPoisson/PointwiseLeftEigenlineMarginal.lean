module

public import NHBandPoisson.PointwiseSpectralAdjoint

/-! The left marginal of the joint law is the prescribed left eigenline
intensity, obtained from the right marginal at the conjugate point. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix ComplexConjugate ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem pointwiseJoint_leftMarginal_eq_right_comap
    (K : Kernel ℂ (BandMatrix W ℓ)) [IsMarkovKernel K]
    (hAdj : adjointSpectralMatrixKernel K=K) (i : Site W ℓ) :
    (spectralEigenlineMatrixKernel K i).map (fun p ↦ p.1.2)=
      ((spectralEigenlineMatrixKernel K i).map (fun p ↦ p.1.1)).comap
        Complex.conjCLE Complex.conjCLE.continuous.measurable := by
  let Q := spectralEigenlineMatrixKernel K i
  let R (p : TwoLineMatrixMark W ℓ) := p.1.1
  let L (p : TwoLineMatrixMark W ℓ) := p.1.2
  have hRight : Measurable R := measurable_fst.fst
  have hLeft : Measurable L := measurable_fst.snd
  change Q.map L=(Q.map R).comap Complex.conjCLE Complex.conjCLE.continuous.measurable
  ext z S hS
  rw [Kernel.comap_apply]
  let F : BandMatrix W ℓ→ℝ≥0∞ := S.indicator 1
  let testRight (p : ℂ × TwoLineMatrixMark W ℓ) := F (R p.2)
  let testLeft (p : ℂ × TwoLineMatrixMark W ℓ) := F (L p.2)
  have hF : Measurable F := measurable_const.indicator hS
  have hGR : Measurable testRight := hF.comp (hRight.comp measurable_snd)
  have hGL : Measurable testLeft := hF.comp (hLeft.comp measurable_snd)
  have hR := lintegral_spectralEigenlineMatrixKernel K i (conj z) hGR
  have hL := lintegral_spectralEigenlineMatrixKernel K i z hGL
  let g (A : BandMatrix W ℓ) := F (pinnedAdjugateEigenlinePair i (A-z • 1)).2
  have hg : Measurable g := hF.comp
    ((measurable_pinnedAdjugateEigenlinePair i).snd.comp
      (continuous_id.sub continuous_const).measurable)
  rw [← lintegral_indicator_one hS,← lintegral_indicator_one hS,
    Kernel.lintegral_map _ hLeft _ hF,Kernel.lintegral_map _ hRight _ hF]
  change (∫⁻ p,testLeft (z,p) ∂Q z)=∫⁻ p,testRight (conj z,p) ∂Q (conj z)
  rw [← hL,← hR]
  change (∫⁻ A,g A ∂K z)=∫⁻ A,F (pinnedAdjugateEigenlinePair i (A-(conj z) • 1)).1 ∂K (conj z)
  calc
    _ = ∫⁻ A,g A ∂adjointSpectralMatrixKernel K z := by rw [hAdj]
    _ = ∫⁻ A,g Aᴴ ∂K (conj z) := lintegral_adjointSpectralMatrixKernel K z hg
    _ = _ := by
      apply lintegral_congr
      intro A
      dsimp only [g,pinnedAdjugateEigenlinePair]
      rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
        Matrix.conjTranspose_conjTranspose]
      rfl

theorem ringPointwiseJoint_leftMarginal (m n : ℕ) (hn : 4≤n+1) :
    let i : Site (m+1) (n+1) := (0,0)
    (spectralEigenlineMatrixKernel (ringPointwiseSpectralMatrixKernel i) i).map
        (fun p ↦ p.1.2)=leftPointwiseEigenlineKernel m n := by
  intro i
  let : IsMarkovKernel (ringPointwiseSpectralMatrixKernel i) :=
    isMarkovKernel_ringPointwiseSpectralMatrixKernel (Nat.succ_pos m) hn i
  rw [pointwiseJoint_leftMarginal_eq_right_comap _
    (ringPointwiseSpectralMatrixKernel_adjoint (Nat.succ_pos m) hn i) i]
  change ((spectralEigenlineMatrixKernel (ringPointwiseSpectralMatrixKernel (0,0)) (0,0)).map
    (fun p ↦ p.1.1)).comap Complex.conjCLE Complex.conjCLE.continuous.measurable=_
  rw [show _=rightPointwiseEigenlineKernel m n from ringPointwiseJoint_rightMarginal m n hn]
  rfl

theorem openPointwiseJoint_leftMarginal (m n : ℕ) :
    let i : Site (m+1) (n+1) := (0,0)
    (spectralEigenlineMatrixKernel (openPointwiseSpectralMatrixKernel i) i).map
        (fun p ↦ p.1.2)=openLeftPointwiseEigenlineKernel m n := by
  intro i
  let : IsMarkovKernel (openPointwiseSpectralMatrixKernel i) :=
    isMarkovKernel_openPointwiseSpectralMatrixKernel (Nat.succ_pos m) (Nat.succ_pos n) i
  rw [pointwiseJoint_leftMarginal_eq_right_comap _
    (openPointwiseSpectralMatrixKernel_adjoint (Nat.succ_pos m) (Nat.succ_pos n) i) i]
  change ((spectralEigenlineMatrixKernel (openPointwiseSpectralMatrixKernel (0,0)) (0,0)).map
    (fun p ↦ p.1.1)).comap Complex.conjCLE Complex.conjCLE.continuous.measurable=_
  rw [show _=openRightPointwiseEigenlineKernel m n from openPointwiseJoint_rightMarginal m n]
  rfl

end NHBandPoisson
