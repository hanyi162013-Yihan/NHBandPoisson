module

public import NHBandPoisson.DiagonalFreeBlockMarginal

/-! The right marginal of the full conditional law is exactly the
pointwise eigenline intensity used in the localization theorems. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix

namespace NHBandPoisson

set_option maxHeartbeats 1600000 in
private theorem rightLineMarginal_eq_of_freeBlockTest (m n : ℕ)
    (O : (OffDiagonalEntry (m+1) (n+1)→ℂ)→BandMatrix (m+1) (n+1)) (hO : Measurable O)
    (D : ℂ × FreeBlockChart m n→ℝ≥0∞) (hD : Measurable D)
    (KFree : Kernel ℂ (FreeBlockChart m n))
    (hKFree : ∀ z,KFree z=normalizedDensityMeasure volume D 0 z)
    (hTop : let i : Site (m+1) (n+1) := (0,0)
      ∀ z,densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity O i) z≠⊤)
    (hPos : let i : Site (m+1) (n+1) := (0,0)
      ∀ z,densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity O i) z≠0)
    (hReg : let i : Site (m+1) (n+1) := (0,0)
      ∀ z,∀ᵐ A ∂pinnedDiagonalMatrixKernel O hO i z,(z,A)∈boxSpectralRegularSet (m+1) (n+1))
    (hTest : let i : Site (m+1) (n+1) := (0,0)
      ∀ z {F : FreeBlockChart m n→ℝ≥0∞},Measurable F →
        (∫⁻ p,pinnedDiagonalSliceDensity O i (z,p)*F (freeRingFiberChart m n p.1)
          ∂pinnedDiagonalSliceSource i)=
        (((m+1)*(n+1):ℕ):ℝ≥0∞)⁻¹*∫⁻ q,D (z,q)*F q) :
    let i : Site (m+1) (n+1) := (0,0)
    (spectralEigenlineMatrixKernel (pinnedDiagonalMatrixKernel O hO i) i).map
        (fun p ↦ p.1.1)=KFree.map freeBlockChartLine := by
  intro i
  let A := BandMatrix (m+1) (n+1)
  let K := pinnedDiagonalMatrixKernel O hO i
  let Q := spectralEigenlineMatrixKernel K i
  let proj (p : TwoLineMatrixMark (m+1) (n+1)) := p.1.1
  let partition := densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity O i)
  let C := ((((m+1)*(n+1):ℕ):ℝ≥0∞)⁻¹)
  have hC : C≠0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hMass (z : ℂ) : partition z=C*densityPartition volume D z := by
    change (∫⁻ p,pinnedDiagonalSliceDensity O i (z,p) ∂pinnedDiagonalSliceSource i)=
      C*∫⁻ q,D (z,q)
    simpa only [mul_one] using hTest z (measurable_const (a:=(1:ℝ≥0∞)))
  have hFin (z : ℂ) : densityPartition volume D z≠⊤ := by
    intro he
    have ht : partition z=⊤ := by rw [hMass,he,ENNReal.mul_top hC]
    exact hTop z ht
  let : IsMarkovKernel K := isMarkovKernel_pinnedDiagonalMatrixKernel _ _ i hTop
  let : IsMarkovKernel KFree := ⟨fun z ↦
    (hKFree z).symm ▸ isProbabilityMeasure_normalizedDensityMeasure _ (hFin z)⟩
  have hProj : Measurable proj := measurable_fst.fst
  change Q.map proj=KFree.map freeBlockChartLine
  ext z S hS
  let F : A→ℝ≥0∞ := S.indicator 1
  let G (q : FreeBlockChart m n) := F (freeBlockChartLine q)
  let H (p : ℂ × TwoLineMatrixMark (m+1) (n+1)) := F (proj p.2)
  have hF : Measurable F := measurable_const.indicator hS
  have hG : Measurable G := hF.comp measurable_freeBlockChartLine
  have hH : Measurable H := hF.comp (hProj.comp measurable_snd)
  have hLine (y : PinnedFreeCoordinates i) :
      freeBlockChartLine (freeRingFiberChart m n y)=
        lineProjector (unitLineRepresentative (ringFiberVector i y)) := by
    let x := (pinnedSpectralCoordinate i).symm (z,y)
    have hEq : (spectralFreeBlockChart m n x).2=freeRingFiberChart m n y := by
      change (spectralFreeBlockChart m n ((pinnedSpectralCoordinate (0,0)).symm (z,y))).2=_
      rw [spectralFreeBlockChart_symm_pinnedSpectralCoordinate]
    rw [← hEq,freeBlockChartLine,freeBlockChartVector_spectralFreeBlockChart,
      show pinnedVector i x=ringFiberVector i y from pinnedVector_symm_spectral_eq_ringFiberVector i z y]
  have hI := lintegral_pinnedDiagonalMatrixKernel_rightLine O hO i hTop z (hPos z) (hReg z) hF
  have hJ := lintegral_spectralEigenlineMatrixKernel K i z hH
  change (∫⁻ B,F (pinnedAdjugateEigenlinePair i (B-z • 1)).1 ∂K z)=∫⁻ p,F (proj p) ∂Q z at hJ
  rw [hJ] at hI
  have hBlock := hTest z hG
  change (∫⁻ p,pinnedDiagonalSliceDensity O i (z,p)*F (freeBlockChartLine (freeRingFiberChart m n p.1))
      ∂pinnedDiagonalSliceSource i)=C*∫⁻ q,D (z,q)*G q at hBlock
  simp_rw [hLine] at hBlock
  have hNorm : (∫⁻ q,D (z,q)*G q)=densityPartition volume D z*(∫⁻ q,G q ∂KFree z) := by
    rw [hKFree z]
    exact lintegral_density_eq_partition_mul _ hD (hFin z) hG
  rw [hNorm,← mul_assoc,← hMass] at hBlock
  have he := (ENNReal.mul_right_inj (hPos z) (hTop z)).mp (hI.symm.trans hBlock)
  rw [← lintegral_indicator_one hS,← lintegral_indicator_one hS,
    Kernel.lintegral_map _ hProj _ hF,Kernel.lintegral_map _ measurable_freeBlockChartLine _ hF]
  exact he

theorem ringPointwiseJoint_rightMarginal (m n : ℕ) (hn : 4≤n+1) :
    let i : Site (m+1) (n+1) := (0,0)
    (spectralEigenlineMatrixKernel (ringPointwiseSpectralMatrixKernel i) i).map
        (fun p ↦ p.1.1)=rightPointwiseEigenlineKernel m n := by
  intro i
  have hW : 0<m+1 := Nat.succ_pos m
  exact rightLineMarginal_eq_of_freeBlockTest m n assembleOffDiagonal
    (continuous_assembleOffDiagonal (m+1) (n+1)).measurable (pinnedLineSliceDensity m n)
    (measurable_pinnedLineSliceDensity m n) (pinnedLineChartLaw m n) (fun _ ↦ rfl)
    (ringPinnedDiagonalSlicePartition_ne_top hW hn i) (fun z ↦ (ringPinnedDiagonalSlicePartition_pos hW hn i z).ne')
    (ae_ringPointwiseSpectralMatrixKernel_regular hW hn i) (lintegral_ringPinnedDiagonalSlice_freeBlockTest m n hn)

theorem openPointwiseJoint_rightMarginal (m n : ℕ) :
    let i : Site (m+1) (n+1) := (0,0)
    (spectralEigenlineMatrixKernel (openPointwiseSpectralMatrixKernel i) i).map
        (fun p ↦ p.1.1)=openRightPointwiseEigenlineKernel m n := by
  intro i
  have hW : 0<m+1 := Nat.succ_pos m
  have hℓ : 0<n+1 := Nat.succ_pos n
  exact rightLineMarginal_eq_of_freeBlockTest m n assembleOpenOffDiagonal
    (continuous_assembleOpenOffDiagonal (m+1) (n+1)).measurable (openPinnedLineSliceDensity m n)
    (measurable_openPinnedLineSliceDensity m n) (openPinnedLineChartLaw m n) (fun _ ↦ rfl)
    (openPinnedDiagonalSlicePartition_ne_top hW hℓ i) (fun z ↦ (openPinnedDiagonalSlicePartition_pos hW hℓ i z).ne')
    (ae_openPointwiseSpectralMatrixKernel_regular hW hℓ i) (lintegral_openPinnedDiagonalSlice_freeBlockTest m n)

end NHBandPoisson
