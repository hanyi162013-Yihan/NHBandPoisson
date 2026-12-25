module

public import NHBandPoisson.RevisedRingAlignment
public import NHBandPoisson.RevisedRingIntegral
public import NHBandPoisson.RingPointwiseProfileIntegral
public import NHBandPoisson.RingGammaKacRiceDensity

/-! Both full ring densities as one common Kac–Rice integral (C.5).
The forced subsets are still summed exactly, before imposing any cutoff. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson.RevisedRing

variable {W n : ℕ}

def normalizedMass (v : BandVector W (n+1)) :=
  pinnedProfileMass (logMassProfile v)

theorem normalizedMass_pos (v : BandVector W (n+1)) (j : Fin (n+1)) :
    0 < normalizedMass v j := pinnedProfileMass_pos _ _

def densityWeight (z : ℂ) (v : BandVector W (n+1)) : ℝ≥0∞ :=
  ((W*(n+1):ℕ):ℝ≥0∞)⁻¹ * rowActionDensity v (z • v) / ENNReal.ofReal (∏ j, normalizedMass v j)

def densityIntegral (i : Site W (n+1)) (z : ℂ) (F : Profile W (n+1) → ℝ) : ℝ≥0∞ :=
  ∫⁻ y in pinnedFreeDomain i, densityWeight z (ringFiberVector i y) *
    ENNReal.ofReal (profileSum i.2 z (normalizedMass (ringFiberVector i y)) F)

theorem weight_eq (z : ℂ) (v : BandVector W (n+1)) (x : ℝ) :
    ((W*(n+1):ℕ):ℝ≥0∞)⁻¹ * rowActionDensity v (z • v) *
      ENNReal.ofReal (x / ∏ j, normalizedMass v j) =
    densityWeight z v * ENNReal.ofReal x := by
  rw [ENNReal.ofReal_div_of_pos (Finset.prod_pos fun j _ ↦ normalizedMass_pos v j),
    densityWeight,div_eq_mul_inv,div_eq_mul_inv,mul_assoc,mul_assoc,mul_comm (ENNReal.ofReal x),← mul_assoc]

theorem spectral_weight (hn : 3 ≤ n+1) (z : ℂ) (a : Fin W) (v : BandVector W (n+1))
    (hv : ∀ b, 0 < blockMass v b) :
    ((W*(n+1):ℕ):ℝ≥0∞)⁻¹ * (rowActionDensity v (z • v) * expectedInvariantJacobian z v) =
      densityWeight z v * ENNReal.ofReal (profileSum a z (normalizedMass v) Profile.intensity) := by
  rw [← mul_assoc,expectedInvariantJacobian_eq_logProfile z a v hv,
    jacobian_eq_profileSum hn a z (pinnedProfileMass_pos (logMassProfile v)) rfl]
  exact weight_eq _ _ _

theorem gamma_weight (hn : 3 ≤ n+1) (z : ℂ) (a : Fin W) (v : BandVector W (n+1))
    (hv : ∀ b, 0 < blockMass v b) :
    ((W*(n+1):ℕ):ℝ≥0∞)⁻¹ * rowActionDensity v (z • v) * gammaAverage z v =
      densityWeight z v * ENNReal.ofReal (profileSum a z (normalizedMass v) Profile.mark) := by
  rw [gammaAverage_log z a v hv,gamma_eq_profileSum hn a z (pinnedProfileMass_pos (logMassProfile v)) rfl]
  exact weight_eq _ _ _

set_option maxHeartbeats 600000 in
theorem jacobian_density (hW : 0<W) (hn : 4≤n+1) (i : Site W (n+1)) (z : ℂ) :
    finiteRingDensity W (n+1) z = densityIntegral i z Profile.intensity := by
  rw [← ringKacRiceDensity_eq_finiteRingDensity hW hn i]
  change (∫⁻ p, ringLineFiberIntegrand i z p ∂ringFiberMeasure i) = _
  rw [ringFiberMeasure,lintegral_prod _ (measurable_ringLineFiberIntegrand i z).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_pinnedFreeDomain i)] with y hy
  let v := ringFiberVector i y
  let x := (pinnedSpectralCoordinate i).symm (z,y)
  have hv : ∀ b, 0 < blockMass v b := blockMass_pos_of_coords_ne_zero hW v hy
  have hx : x ∈ pinnedDomain i := by
    change ∀ j,pinnedVector i x j≠0
    rw [pinnedVector_symm_spectral_eq_ringFiberVector]
    exact hy
  have h := lintegral_ringLineFiber_rows hW (by omega : 3≤n+1) i z y hy
  dsimp only at h
  have hpin : x i = z := pinnedSpectralCoordinate_symm_pin i z y
  rw [expectedPinnedSquaredJacobian_eq_invariant i hx,hpin,pinnedSpectralCoordinate_symm_pin,
    pinnedVector_symm_spectral_eq_ringFiberVector] at h
  exact h.trans (spectral_weight (by omega) z i.2 v hv)

def gammaIntegrand (i : Site W n) (z : ℂ) (p : RingEigenlineFiber i) :=
  ringFiberBaseWeight i p*ENNReal.ofReal (Real.exp (-ringFiberCost i p*‖z‖^2)*
    gammaAdjugateNumerator Adjacent (ringFiberShiftedMatrix i p z))

theorem gamma_rows (hW : 0<W) (hn : 3≤n) (i : Site W n) (z : ℂ)
    (y : PinnedFreeCoordinates i) (hy : y ∈ pinnedFreeDomain i) :
    let v := ringFiberVector i y
    (∫⁻ b, gammaIntegrand i z (y,b) ∂rowsLaw W n) =
      ((W*n:ℕ):ℝ≥0∞)⁻¹ * rowActionDensity v (z • v) * gammaAverage z v := by
  intro v
  let G (b : BandRows W n) :=
    ENNReal.ofReal (gammaAdjugateNumerator Adjacent (conditionedMatrix v (z • v) b-z • 1))
  have hm : Measurable G := ENNReal.measurable_ofReal.comp
    ((continuous_gammaAdjugateNumerator Adjacent).comp
      (((continuous_conditionedMatrix v).comp (continuous_const.prodMk continuous_id)).sub
        continuous_const)).measurable
  have hv := blockMass_pos_of_coords_ne_zero hW v hy
  rw [gammaAverage_rows, ← lintegral_const_mul _ hm]
  apply lintegral_congr
  intro b
  rw [rowActionDensity_at_smul_eq_gaussian_cost hn hW v hv z, gammaIntegrand,
    ENNReal.ofReal_mul (Real.exp_nonneg _)]
  unfold ringFiberBaseWeight ringFiberCost ringFiberShiftedMatrix G v
  ac_rfl

def gammaJoint (i : Site W n) (p : RingEigenlineFiber i × ℂ) :=
  ringFiberBaseWeight i p.1*ENNReal.ofReal (Real.exp (-ringFiberCost i p.1*‖p.2‖^2)*
    gammaAdjugateNumerator Adjacent (ringFiberShiftedMatrix i p.1 p.2))

theorem measurable_gammaJoint (i : Site W n) : Measurable (gammaJoint i) :=
  measurable_ringGammaKacRiceIntegrand i

theorem measurable_gammaIntegrand (i : Site W n) (z : ℂ) :
    Measurable (gammaIntegrand i z) := by
  have he : Measurable (fun p : RingEigenlineFiber i ↦ (p,z)) :=
    measurable_id.prodMk measurable_const
  show Measurable (gammaJoint i ∘ fun p ↦ (p,z))
  exact (measurable_gammaJoint i).comp he

theorem gamma_iterated (i : Site W n) (z : ℂ) :
    ringGammaKacRiceDensity i z =
      ∫⁻ y in pinnedFreeDomain i, ∫⁻ b, gammaIntegrand i z (y,b) ∂rowsLaw W n := by
  change (∫⁻ p, gammaIntegrand i z p ∂ringFiberMeasure i) = _
  rw [ringFiberMeasure,lintegral_prod _ (measurable_gammaIntegrand i z).aemeasurable]

theorem gamma_density (hW : 0<W) (hn : 3≤n+1) (i : Site W (n+1)) (z : ℂ) :
    ringGammaKacRiceDensity i z = densityIntegral i z Profile.mark := by
  rw [gamma_iterated,densityIntegral]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_pinnedFreeDomain i)] with y hy
  let v := ringFiberVector i y
  have hv : ∀ b, 0 < blockMass v b := blockMass_pos_of_coords_ne_zero hW v hy
  exact (gamma_rows hW hn i z y hy).trans (gamma_weight hn z i.2 v hv)

theorem marked_density (hW : 0<W) (hn : 4≤n+1) :
    ∀ᵐ z : ℂ, columnRingMarked W (n+1) z =
      densityIntegral (firstBandSite hW (Nat.succ_pos n)) z Profile.mark := by
  filter_upwards [ae_ringMarkedDensity_one_eq_ringGammaKacRiceDensity hW hn (Nat.succ_pos n)]
    with z hz
  exact hz.trans (gamma_density hW (by omega) _ z)

end NHBandPoisson.RevisedRing
