module

public import NHBandPoisson.CrossoverConeHeatLawIdentification
public import NHBandPoisson.CrossoverConeAmbientVolume
public import NHBandPoisson.CrossoverConeWeylFactorIndependence

/-! The analytic radial heat formula gives the exact invariant-volume
density of the free cone transition from every positive-definite start. -/

@[expose] public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "U[" k "]" => ComplexUnitary (Fin k)
local notation "V[" k "]" => Fin k → ℝ
local notation "P[" k "]" => CrossoverPositiveCone k

private theorem crossoverConeRadialVolumeScale_pos (k : ℕ) :
    0<crossoverConeRadialVolumeScale k := by
  unfold crossoverConeRadialVolumeScale
  exact div_pos (by positivity) (ginibreWeylGaussianMass_pos k)

theorem crossoverConeContinuousRadialHeatKernel_zero_perm {k : ℕ} {T : ℝ} (hT : 0<T)
    (x : V[k]) (hx : Injective x) (σ : Equiv.Perm (Fin k)) :
    crossoverConeContinuousRadialHeatKernel T 0 (x ∘ σ) =
      crossoverConeContinuousRadialHeatKernel T 0 x := by
  let s : ℝ := (↑(Equiv.Perm.sign σ) : ℤ)
  have hs : s^2=1 := by
    rcases Int.isUnit_eq_one_or (Equiv.Perm.sign σ).isUnit with h | h <;> simp [s,h]
  have hW : crossoverConeWeylDenominator (x ∘ σ) = s*crossoverConeWeylDenominator x :=
    Matrix.det_permute' σ (Matrix.of fun i j : Fin k ↦
      Real.exp (((i.val:ℝ)-ginibreWeylFrequencyCenter k)*x j))
  have h := crossoverConeIdentityRadialHeatDensity_perm hT x σ
  unfold crossoverConeIdentityRadialHeatDensity at h
  rw [hW,mul_pow,hs,one_mul] at h
  have hV : crossoverConeWeylDenominator x ≠ 0 := by
    rw [crossoverConeWeylDenominator_eq_vandermonde]
    exact mul_ne_zero (Real.exp_ne_zero _)
      (Matrix.det_vandermonde_ne_zero_iff.mpr (Real.exp_injective.comp hx))
  exact mul_right_cancel₀ (pow_ne_zero _ hV) h

def crossoverConeIdentityHeatDensity (k : ℕ) (T : ℝ) (Q : M[k+1]) : ℝ≥0∞ :=
  (ENNReal.ofReal (crossoverConeRadialVolumeScale (k+1)))⁻¹ *
    ENNReal.ofReal (crossoverConeContinuousRadialHeatKernel T 0 (crossoverConeSortedLogSpectrum Q))

set_option maxHeartbeats 1200000 in
theorem measurable_crossoverConeIdentityHeatDensity (k : ℕ) (T : ℝ) :
    Measurable (crossoverConeIdentityHeatDensity k T) := by
  let c : ℝ≥0∞ := (ENNReal.ofReal (crossoverConeRadialVolumeScale (k+1)))⁻¹
  let F (Q : M[k+1]) : V[k+1] × V[k+1] := (0,crossoverConeSortedLogSpectrum Q)
  have hF : Measurable F := measurable_const.prodMk (measurable_crossoverConeSortedLogSpectrum (k+1))
  have hK := (continuous_crossoverConeContinuousRadialHeatKernel (k := k+1) T).measurable
  have h := (hK.comp hF).ennreal_ofReal
  change Measurable (fun Q : M[k+1] ↦ ENNReal.ofReal (crossoverConeContinuousRadialHeatKernel T 0
    (crossoverConeSortedLogSpectrum Q))) at h
  unfold crossoverConeIdentityHeatDensity
  exact (measurable_const (a := c)).mul h

set_option maxHeartbeats 2400000 in
theorem crossoverConeIdentityHeatOrbitalLaw_eq_withDensity {T : ℝ} (hT : 0<T) (k : ℕ) :
    (crossoverConeIdentityHeatOrbitalLaw (k+1) hT : Measure M[k+1]) =
      (crossoverConeInvariantVolume k).withDensity (crossoverConeIdentityHeatDensity k T) := by
  let ω := crossoverConeWeylOrbitalMeasure (k+1)
  let R := crossoverConeOrbitalReadout (k+1)
  let ν := Measure.pi fun _ : Fin (k+1) ↦ (volume : Measure ℝ)
  let H := complexUnitaryHaar (Fin (k+1))
  let w (y : V[k+1]) := ENNReal.ofReal (crossoverConeWeylDenominator y^2)
  let c := ENNReal.ofReal (crossoverConeRadialVolumeScale (k+1))
  let F := crossoverConeIdentityHeatDensity k T
  let K (p : V[k+1] × U[k+1]) := ENNReal.ofReal (crossoverConeContinuousRadialHeatKernel T (0:V[k+1]) p.1)
  have hc : c≠0 := (ENNReal.ofReal_pos.mpr (crossoverConeRadialVolumeScale_pos (k+1))).ne'
  have hct : c≠⊤ := ENNReal.ofReal_ne_top
  have hR : Measurable R := (continuous_crossoverConeOrbitalReadout (k+1)).measurable
  have hF : Measurable F := measurable_crossoverConeIdentityHeatDensity k T
  have hP : Continuous (fun p : V[k+1] × U[k+1] ↦ ((0:V[k+1]),p.1)) :=
    continuous_const.prodMk continuous_fst
  have hK : Measurable K := ((continuous_crossoverConeContinuousRadialHeatKernel (k := k+1) T).comp hP).measurable.ennreal_ofReal
  have hw : Measurable w := by
    unfold w crossoverConeWeylDenominator
    exact (((continuous_matrix fun i j ↦ Real.continuous_exp.comp
      ((continuous_apply j).const_mul _)).matrix_det).pow 2).measurable.ennreal_ofReal
  have hInj : ∀ᵐ x ∂ν.withDensity w, Injective x := by
    apply (ae_withDensity_iff hw).mpr
    filter_upwards with x hx
    by_contra h
    exact hx (by simp [w,crossoverConeWeylDenominator_eq_zero_of_not_injective h])
  have hAe : ∀ᵐ p : V[k+1] × U[k+1] ∂ω, Injective p.1 := by
    apply (ae_map_iff measurable_fst.aemeasurable (measurableSet_crossoverWeylInjectiveSpectra (k+1))).mp
    change ∀ᵐ y ∂((ν.withDensity w).prod H).map Prod.fst, Injective y
    rw [Measure.map_fst_prod,measure_univ,one_smul]
    exact hInj
  have hRead : (fun p ↦ F (R p)) =ᵐ[ω] (c⁻¹ • K) := by
    filter_upwards [hAe] with p hp
    change c⁻¹ * ENNReal.ofReal (crossoverConeContinuousRadialHeatKernel T 0
      (crossoverConeSortedLogSpectrum (R p))) = c⁻¹*K p
    have hSpec : crossoverConeSortedLogSpectrum (R p) = p.1 ∘ Tuple.sort p.1 := by
      unfold R crossoverConeOrbitalReadout
      rw [crossoverConeSortedLogSpectrum_orbital,crossoverWeylChamberSpectrum_eq_tupleSort hp]
    rw [hSpec,crossoverConeContinuousRadialHeatKernel_zero_perm hT p.1 hp]
  rw [crossoverConeIdentityHeatOrbitalLaw_eq_map_withDensity (k+1) hT,
    crossoverConeInvariantVolume_eq_orbitalReadout,withDensity_smul_measure]
  change (ω.withDensity K).map R = c • (ω.map R).withDensity F
  rw [← map_withDensity_comp_measurable ω hR hF,withDensity_congr_ae hRead,
    withDensity_smul _ hK,Measure.map_smul _ hR.aemeasurable,smul_smul,
    ENNReal.mul_inv_cancel hc hct,one_smul]

def crossoverConeHeatTransitionDensity (k : ℕ) (T : ℝ) (P : P[k+1]) (Q : M[k+1]) : ℝ≥0∞ :=
  crossoverConeIdentityHeatDensity k T (crossoverConeFactorCongruence (crossoverPositiveConeCholeskyFactor k P)⁻¹ Q)

theorem measurable_crossoverConeHeatTransitionDensity (k : ℕ) (T : ℝ) (P : P[k+1]) :
    Measurable (crossoverConeHeatTransitionDensity k T P) :=
  (measurable_crossoverConeIdentityHeatDensity k T).comp
    (measurable_crossoverConeFactorCongruence _)

theorem map_val_crossoverFreeWeylConeKernel_eq_heatTransitionDensity {T : ℝ} (hT : 0<T)
    (k : ℕ) (P : P[k+1]) :
    (crossoverFreeWeylConeKernel T k P).map Subtype.val =
      (crossoverConeInvariantVolume k).withDensity (crossoverConeHeatTransitionDensity k T P) := by
  let A := crossoverPositiveConeCholeskyFactor k P
  let F := crossoverConeFactorCongruence A
  let G := crossoverConeFactorCongruence A⁻¹
  let ν := crossoverConeInvariantVolume k
  let f := crossoverConeIdentityHeatDensity k T
  let g := crossoverConeHeatTransitionDensity k T P
  have hGram : A*Aᴴ=P.val := crossoverPositiveConeCholeskyFactor_gram k P
  have hA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp
    (isUnit_of_mul_isUnit_left (hGram.symm ▸ P.property.isUnit))
  have hF : Measurable F := measurable_crossoverConeFactorCongruence A
  have hg : Measurable g := measurable_crossoverConeHeatTransitionDensity k T P
  have hν : ν.map F = ν := map_crossoverConeInvariantVolume_congruence_isUnit k hA
  have hEq : G ∘ F = id := by
    unfold G F
    rw [crossoverConeFactorCongruence_comp,Matrix.nonsing_inv_mul A hA]
    funext Q
    change ((1:M[k+1])*Q)*(1:M[k+1])ᴴ = Q
    simp
  rw [map_val_crossoverFreeWeylConeKernel hT k P,crossoverFreeWeylConeTerminalLaw_eq_identityHeatOrbitalLaw hT k,
    crossoverConeIdentityHeatOrbitalLaw_eq_withDensity hT k]
  change (ν.withDensity f).map F = ν.withDensity g
  have h : (fun Q ↦ g (F Q)) = f := by
    funext Q
    change f (G (F Q)) = f Q
    exact congrArg f (congrFun hEq Q)
  calc
    _ = (ν.withDensity (fun Q ↦ g (F Q))).map F := by rw [h]
    _ = (ν.map F).withDensity g := map_withDensity_comp_measurable ν hF hg
    _ = _ := congrArg (fun μ : Measure M[k+1] ↦ μ.withDensity g) hν

end NHBandPoisson
