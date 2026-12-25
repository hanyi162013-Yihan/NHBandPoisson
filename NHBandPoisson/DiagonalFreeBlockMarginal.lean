module

public import NHBandPoisson.DiagonalRightLineChart
public import NHBandPoisson.OpenPointwiseEigenlineKernel

/-! Integrating out the off-diagonal entries gives the full free
block chart law, with its radial and log-profile factors. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators Matrix

namespace NHBandPoisson

private theorem lintegral_pinnedDiagonalSlice_freeBlockTest (m n : ℕ)
    (O : (OffDiagonalEntry (m+1) (n+1)→ℂ)→BandMatrix (m+1) (n+1)) (hO : Measurable O)
    (z : ℂ) (L : ℂ→(Fin n→ℝ)→ℝ≥0∞) (hL : Measurable (L z))
    (hRows : let i : Site (m+1) (n+1) := (0,0)
      ∀ x∈pinnedDomain i,
        (∫⁻ b,pinnedIntensityWeight (O b) i x ∂offDiagonalLaw (m+1) (n+1))=
          (∏ j,(ENNReal.ofReal (blockMass (pinnedVector i x) j^(m+1)))⁻¹)*
            L (x i) (logMassProfile (pinnedVector i x)))
    {F : FreeBlockChart m n→ℝ≥0∞} (hF : Measurable F) :
    let i : Site (m+1) (n+1) := (0,0)
    (∫⁻ p,pinnedDiagonalSliceDensity O i (z,p)*F (freeRingFiberChart m n p.1)
        ∂pinnedDiagonalSliceSource i)=
      (((m+1)*(n+1):ℕ):ℝ≥0∞)⁻¹*
        ∫⁻ q,separatedProfileRadialWeight q*L z (separatedLogMassProfile q)*F q := by
  intro i
  let e := freeRingFiberChart m n
  let C := ((((m+1)*(n+1):ℕ):ℝ≥0∞)⁻¹)
  let H (q : FreeBlockChart m n) := separatedProfileRadialWeight q*L z (separatedLogMassProfile q)
  let G (y : PinnedFreeCoordinates i) := F (e y)
  let J (y : PinnedFreeCoordinates i) := C*H (e y)
  have hE : Measurable e := measurable_freeRingFiberChart m n
  have hG : Measurable G := hF.comp hE
  have hH : Measurable H := (measurable_separatedProfileRadialWeight m n).mul
    (hL.comp (measurable_separatedLogMassProfile m n))
  have hHF : Measurable (fun q ↦ H q*F q) := hH.mul hF
  have hRows' (y : PinnedFreeCoordinates i) (hy : y∈pinnedFreeDomain i) :
      (∫⁻ b,pinnedDiagonalSliceDensity O i (z,y,b) ∂offDiagonalLaw (m+1) (n+1))=J y := by
    let x := (pinnedSpectralCoordinate i).symm (z,y)
    let T (b : OffDiagonalEntry (m+1) (n+1)→ℂ) := (O b,x)
    let B (p : BandMatrix (m+1) (n+1) × BandVector (m+1) (n+1)) := pinnedIntensityWeight p.1 i p.2
    have hT : Measurable T := hO.prodMk measurable_const
    have hB : Measurable B := measurable_pinnedIntensityWeight i
    have hB' : Measurable (fun b ↦ pinnedIntensityWeight (O b) i x) := by
      change Measurable (B ∘ T)
      exact hB.comp hT
    have hx : x∈pinnedDomain i := by
      change ∀ j,pinnedVector i x j≠0
      rw [show pinnedVector i x=ringFiberVector i y from pinnedVector_symm_spectral_eq_ringFiberVector i z y]
      exact hy
    have hz : x i=z := pinnedSpectralCoordinate_symm_pin i z y
    have hxy : (spectralFreeBlockChart m n x).2=e y := by
      change (spectralFreeBlockChart m n ((pinnedSpectralCoordinate (0,0)).symm (z,y))).2=e y
      rw [spectralFreeBlockChart_symm_pinnedSpectralCoordinate]
    have hR : separatedProfileRadialWeight (spectralFreeBlockChart m n x).2=
        ∏ j,(ENNReal.ofReal (blockMass (pinnedVector i x) j^(m+1)))⁻¹ :=
      separatedProfileRadialWeight_eq m n x
    have hM : separatedLogMassProfile (spectralFreeBlockChart m n x).2=logMassProfile (pinnedVector i x) :=
      separatedLogMassProfile_eq m n x
    change (∫⁻ b,C*pinnedIntensityWeight (O b) i x ∂offDiagonalLaw (m+1) (n+1))=C*H (e y)
    rw [lintegral_const_mul _ hB',hRows x hx,← hR,← hM,hxy,hz]
  rw [lintegral_pinnedDiagonalSlice_first O hO i z hG hRows',
    Measure.restrict_eq_self_of_ae_mem (ae_mem_pinnedFreeDomain_volume i)]
  change (∫⁻ y,C*H (e y)*F (e y))=C*∫⁻ q,H q*F q
  simp_rw [mul_assoc]
  have hGF : Measurable (fun y ↦ H (e y)*F (e y)) := hHF.comp hE
  rw [lintegral_const_mul _ hGF]
  exact congrArg (fun u : ℝ≥0∞ ↦ C*u) ((measurePreserving_freeRingFiberChart m n).lintegral_comp hHF)

theorem lintegral_ringPinnedDiagonalSlice_freeBlockTest (m n : ℕ) (hn : 4≤n+1) (z : ℂ)
    {F : FreeBlockChart m n→ℝ≥0∞} (hF : Measurable F) :
    let i : Site (m+1) (n+1) := (0,0)
    (∫⁻ p,pinnedDiagonalSliceDensity assembleOffDiagonal i (z,p)*F (freeRingFiberChart m n p.1)
      ∂pinnedDiagonalSliceSource i)=
      (((m+1)*(n+1):ℕ):ℝ≥0∞)⁻¹*∫⁻ q,pinnedLineSliceDensity m n (z,q)*F q := by
  intro i
  let L (w : ℂ) (x : Fin n→ℝ) := logProfileWeightWidth m n (w,x)
  have hL : Measurable (L z) := (measurable_logProfileWeightWidth m n).comp measurable_prodMk_left
  refine lintegral_pinnedDiagonalSlice_freeBlockTest m n assembleOffDiagonal
    (continuous_assembleOffDiagonal (m+1) (n+1)).measurable z L hL ?_ hF
  intro j x hx
  rw [pinnedIntensityWeight_eq_gaussianRegression (Nat.succ_pos m) j hx]
  exact ringActionWeight_expectedJacobian_eq_logWeight m n (by omega) j x hx

set_option maxHeartbeats 1000000 in
theorem lintegral_openPinnedDiagonalSlice_freeBlockTest (m n : ℕ) (z : ℂ)
    {F : FreeBlockChart m n→ℝ≥0∞} (hF : Measurable F) :
    let i : Site (m+1) (n+1) := (0,0)
    (∫⁻ p,pinnedDiagonalSliceDensity assembleOpenOffDiagonal i (z,p)*F (freeRingFiberChart m n p.1)
      ∂pinnedDiagonalSliceSource i)=
      (((m+1)*(n+1):ℕ):ℝ≥0∞)⁻¹*∫⁻ q,openPinnedLineSliceDensity m n (z,q)*F q := by
  intro i
  let L := openRightUnmarkedLogWeight m n
  let A (p : ℂ × (Fin n→ℝ)) := openRightUnmarkedLogWeight m n p.1 p.2
  let T (x : Fin n→ℝ) := (z,x)
  have hA : Measurable A := measurable_openRightUnmarkedLogWeight m n
  have hT : Measurable T := measurable_const.prodMk measurable_id
  have hL : Measurable (L z) := by
    change Measurable (A ∘ T)
    exact hA.comp hT
  refine lintegral_pinnedDiagonalSlice_freeBlockTest m n assembleOpenOffDiagonal
    (continuous_assembleOpenOffDiagonal (m+1) (n+1)).measurable z L hL ?_ hF
  intro j x hx
  rw [openPinnedIntensityWeight_eq_gaussianRegression (Nat.succ_pos m) j hx]
  exact openProjectiveWeight_expectedJacobian_eq_logWeight m n j x hx

end NHBandPoisson
