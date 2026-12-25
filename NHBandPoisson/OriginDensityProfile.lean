module

public import NHBandPoisson.FreeRingFiberChart
public import NHBandPoisson.OriginDensityComparison
public import NHBandPoisson.PinnedLineKernel

/-! Fixed-parameter radial integration identifies the profile weights in
the origin density. This is a pointwise identity in the spectral parameter. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 1500000 in
theorem originRingWeightedDensity_logMassProfile (n k : ℕ)
    (hℓ : 4≤k+1) {F : (Fin k → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    originRingWeightedDensity ((0,0) : Site (n+2) (k+1)) (fun v ↦ F (logMassProfile v))=
      ((((n+2)*(k+1):ℕ):ℝ≥0∞)⁻¹*pinnedChartMassConstantWidth (n+1) k)*
        ∫⁻ y, logProfileWeight n k (0,y)*F y := by
  let W := n+2
  let L := k+1
  let i : Site W L := (0,0)
  let c := (((W*L:ℕ):ℝ≥0∞)⁻¹)
  let H (p : FreeBlockChart (n+1) k) :=
    pinnedLineSliceDensity (n+1) k (0,p)*F (separatedLogMassProfile p)
  let e := freeRingFiberChart (n+1) k
  have hH : Measurable H := ((measurable_pinnedLineSliceDensity (n+1) k).comp
    (measurable_const.prodMk measurable_id)).mul (hF.comp (measurable_separatedLogMassProfile (n+1) k))
  unfold originRingWeightedDensity
  rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_pinnedFreeDomain_volume i)]
  have hInt :
      (∫⁻ y : PinnedFreeCoordinates i, ringFiberBaseWeight i (y,0)*
        expectedInvariantJacobian 0 (ringFiberVector i y)*F (logMassProfile (ringFiberVector i y)))=
        ∫⁻ y, c*H (e y) := by
    apply lintegral_congr_ae
    filter_upwards [ae_mem_pinnedFreeDomain_volume i] with y hy
    let x := (pinnedSpectralCoordinate i).symm (0,y)
    let v := ringFiberVector i y
    let u := logMassProfile v
    let m (b : Fin L) := blockMass v b ^ W
    have hW : 0<W := by unfold W; omega
    have hv := blockMass_pos_of_coords_ne_zero hW v hy
    have hm (b : Fin L) : 0<m b := pow_pos (hv b) _
    have hmp : 0<∏ b, m b := Finset.prod_pos fun b _ ↦ hm b
    have hInv : (ENNReal.ofReal (∏ b, m b))⁻¹=∏ b, (ENNReal.ofReal (m b))⁻¹ := by
      rw [← ENNReal.ofReal_inv_of_pos hmp,← Finset.prod_inv_distrib,
        ENNReal.ofReal_prod_of_nonneg (fun b _ ↦ inv_nonneg.mpr (hm b).le)]
      exact Finset.prod_congr rfl fun b _ ↦ ENNReal.ofReal_inv_of_pos (hm b)
    have hS : separatedLogMassProfile (e y)=u := separatedLogMassProfile_eq (n+1) k x
    have hR : separatedProfileRadialWeight (e y)=∏ b, (ENNReal.ofReal (m b))⁻¹ :=
      separatedProfileRadialWeight_eq (n+1) k x
    have hAct := rowActionDensity_at_smul_eq_periodicEnergy (by unfold L; omega : 3≤L) hW v hv 0
    change (c*rowActionDensity v 0)*expectedInvariantJacobian 0 v*F u=c*H (e y)
    unfold H pinnedLineSliceDensity
    rw [hS,hR,expectedInvariantJacobian_eq_logProfile 0 0 v hv]
    rw [zero_smul,logMassIncrements_eq_pinnedProfile v] at hAct
    rw [hAct]
    unfold logProfileWeightWidth profileSpectralWeightWidth profileGibbsEnergyWidth profileJacobianWidth
    rw [ENNReal.ofReal_div_of_pos hmp,ENNReal.ofReal_mul (by positivity),div_eq_mul_inv,hInv]
    change _ = c*((∏ b, (ENNReal.ofReal (m b))⁻¹)*
      ((profileSpectralWeight n k 0*profileGibbsEnergy n k (0,u))*profileJacobian n k (0,u))*F u)
    unfold u profileSpectralWeight profileGibbsEnergy profileJacobian
    ac_rfl
  rw [hInt]
  change (∫⁻ y : PinnedFreeCoordinates i,c*(H ∘ e) y)=_
  rw [lintegral_const_mul _ (hH.comp (measurable_freeRingFiberChart (n+1) k))]
  simp only [Function.comp_apply]
  rw [(measurePreserving_freeRingFiberChart (n+1) k).lintegral_comp hH]
  unfold H
  rw [lintegral_pinnedLineSliceDensity_profile (n+1) k 0 hF,mul_assoc]
  rfl

set_option maxHeartbeats 950000 in
theorem originRingWeightedDensity_increments (n k : ℕ) (hℓ : 4≤k+1)
    {F : RingIncrements (k+1) → ℝ≥0∞} (hF : Measurable F) :
    originRingWeightedDensity ((0,0) : Site (n+2) (k+1))
      (fun v ↦ F (pinnedIncrementEquiv k (logMassProfile v)))=
      ((((n+2)*(k+1):ℕ):ℝ≥0∞)⁻¹*pinnedChartMassConstantWidth (n+1) k*profileSpectralWeight n k 0)*
      ∫⁻ y, ringProfileWeight n k 0 y*F y ∂pinnedIncrementMeasure k := by
  let e := pinnedIncrementEquiv k
  let H (y : RingIncrements (k+1)) := ringProfileWeight n k 0 y*F y
  have hH : Measurable H := (measurable_ringProfileWeight n k 0).mul hF
  have hF' : Measurable (fun y : Fin k → ℝ ↦ F (e y)) := hF.comp e.continuous.measurable
  change originRingWeightedDensity ((0,0) : Site (n+2) (k+1)) (fun v ↦ F (e (logMassProfile v)))=_
  rw [originRingWeightedDensity_logMassProfile n k hℓ hF']
  have h (y : Fin k → ℝ) : logProfileWeight n k (0,y)*F (e y)=profileSpectralWeight n k 0*H (e y) := by
    rw [logProfileWeight_eq_ringProfileWeight,mul_assoc]
  simp_rw [h]
  change _*(∫⁻ y : Fin k → ℝ,profileSpectralWeight n k 0*(H ∘ e) y)=_
  rw [lintegral_const_mul _ (hH.comp e.continuous.measurable),← mul_assoc,lintegral_pinnedIncrementMeasure hH]
  rfl

theorem maxRingLogMassIncrement_eq_profile (n k : ℕ) (v : BandVector (n+2) (k+1)) :
    maxRingLogMassIncrement v=‖(pinnedIncrementEquiv k (logMassProfile v)).val‖ := by
  rw [maxRingLogMassIncrement,pinnedIncrementEquiv_val,logMassIncrements_eq_pinnedProfile,pinnedRealProfile]

theorem originRingKacRiceDensity_ne_top (n k : ℕ) (hℓ : 4≤k+1) :
    ringKacRiceDensity ((0,0) : Site (n+2) (k+1)) 0≠⊤ := by
  rw [← originRingWeightedDensity_one,
    originRingWeightedDensity_logMassProfile n k hℓ (measurable_const (a := (1:ℝ≥0∞)))]
  simp only [mul_one]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.mpr (by exact_mod_cast (show 0<(n+2)*(k+1) by positivity).ne'))
    (pinnedChartMassConstantWidth_ne_top _ _)) (pinnedProfilePartition_ne_top (n+1) k hℓ 0)

end NHBandPoisson
