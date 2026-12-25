module

public import NHBandPoisson.CrossoverConeActualTiltedGaussian
public import NHBandPoisson.PoissonNearestGapCoordinateLaw

/-! After equality of the tilted additive Gaussian orbits, sorting their
spectra and undoing the positive tilt gives the finite-time cone heat law. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "U[" k "]" => ComplexUnitary (Fin k)
local notation "V[" k "]" => Fin k → ℝ
local notation "Y[" k "]" => CrossoverWeylChamber k
local notation "E[" k "]" => EuclideanSpace ℝ (GinibreHermitianComponent k)

private theorem crossoverConeWeylRatio_perm {k : ℕ} (x : V[k]) (hx : Injective x)
    (σ : Equiv.Perm (Fin k)) : crossoverConeWeylRatio (x ∘ σ) = crossoverConeWeylRatio x := by
  let s : ℝ := (↑(Equiv.Perm.sign σ) : ℤ)
  have hs : s ≠ 0 := by
    rcases Int.isUnit_eq_one_or (Equiv.Perm.sign σ).isUnit with h | h <;> simp [s,h]
  have hV : (Matrix.vandermonde (x ∘ σ)).det = s*(Matrix.vandermonde x).det :=
    Matrix.det_permute σ (Matrix.vandermonde x)
  have hW : crossoverConeWeylDenominator (x ∘ σ) = s*crossoverConeWeylDenominator x :=
    Matrix.det_permute' σ (Matrix.of fun i j : Fin k ↦
      Real.exp (((i.val:ℝ)-ginibreWeylFrequencyCenter k)*x j))
  rw [crossoverConeWeylDenominator_eq_vandermonde_mul_ratio,
    crossoverConeWeylDenominator_eq_vandermonde_mul_ratio,hV,← mul_assoc] at hW
  exact mul_left_cancel₀ (mul_ne_zero hs (Matrix.det_vandermonde_ne_zero_iff.mpr hx)) hW

private theorem crossoverWeylChamberSort_eq {k : ℕ} (x : Y[k]) :
    crossoverWeylChamberSort k x.val = x := by
  apply Subtype.ext
  rw [crossoverWeylChamberSort_val x.property.injective]
  rw [Tuple.sort_eq_refl_iff_monotone.mpr x.property.monotone]
  rfl

def crossoverConeChamberFromScaledAdditive {k : ℕ} (T : ℝ) (b : E[k]) : Y[k] :=
  crossoverWeylChamberSort k (fun i ↦ Real.sqrt T*crossoverConeSortedAdditiveSpectrum b i)

theorem measurable_crossoverConeChamberFromScaledAdditive (k : ℕ) (T : ℝ) :
    Measurable (crossoverConeChamberFromScaledAdditive (k := k) T) :=
  (measurable_crossoverWeylChamberSort k).comp (Measurable.of_eval fun i ↦
    ((measurable_crossoverConeSortedAdditiveSpectrum k).eval (a := i)).const_mul _)

set_option maxHeartbeats 1200000 in
theorem crossoverConeChamberFromScaledAdditive_orbital {k : ℕ} {T : ℝ} (hT : 0<T)
    (x : V[k]) (hx : Injective x) (u : U[k]) :
    crossoverConeChamberFromScaledAdditive T
      (ginibreHermitianOrbitalReadout ((fun i ↦ (Real.sqrt T)⁻¹*x i),u)) =
      crossoverWeylChamberSort k x := by
  let y (i : Fin k) := (Real.sqrt T)⁻¹*x i
  let σ := Tuple.sort y
  have hT₀ := (Real.sqrt_pos.mpr hT).ne'
  have hM : Monotone (x ∘ σ) := by
    intro i j hij
    exact (mul_le_mul_iff_of_pos_left (inv_pos.mpr (Real.sqrt_pos.mpr hT))).mp
      (Tuple.monotone_sort y hij)
  have hSort : x ∘ Tuple.sort x = x ∘ σ := (Tuple.comp_sort_eq_comp_iff_monotone.mpr hM).symm
  unfold crossoverConeChamberFromScaledAdditive
  change crossoverWeylChamberSort k (fun i ↦ Real.sqrt T*
    crossoverConeSortedAdditiveSpectrum (ginibreHermitianOrbitalReadout (y,u)) i) = _
  rw [crossoverConeSortedAdditiveSpectrum_orbital]
  have h : (fun i ↦ Real.sqrt T*(y ∘ Tuple.sort y) i) = x ∘ Tuple.sort x := by
    rw [hSort]
    funext i
    change Real.sqrt T*((Real.sqrt T)⁻¹*x (σ i)) = x (σ i)
    rw [← mul_assoc,mul_inv_cancel₀ hT₀,one_mul]
  rw [h,← crossoverWeylChamberSort_val hx]
  exact crossoverWeylChamberSort_eq _

theorem map_crossoverConeActualTiltedLogOrbit_chamber {T : ℝ} (hT : 0<T) (k : ℕ) :
    (crossoverConeActualTiltedLogOrbit k T).map (crossoverConeChamberFromScaledAdditive T) =
      (crossoverFreeWeylConeChamberKernel k T (crossoverConeDiagonalState (0 : V[k+1]))).withDensity
        (fun x ↦ crossoverConeReciprocalWeylTilt x.val) := by
  let R := crossoverConeChamberFromScaledAdditive (k := k+1) T
  let S := crossoverConeScaledChamberOrbitalReadout (k := k+1) T
  have hR := measurable_crossoverConeChamberFromScaledAdditive (k+1) T
  have hS := (continuous_crossoverConeScaledChamberOrbitalReadout (k+1) T).measurable
  unfold crossoverConeActualTiltedLogOrbit
  rw [Measure.map_map hR hS]
  have h : R ∘ S = Prod.fst := by
    funext p
    change R (S p) = p.1
    unfold R S crossoverConeScaledChamberOrbitalReadout
    rw [crossoverConeChamberFromScaledAdditive_orbital hT p.1.val p.1.property.injective p.2,
      crossoverWeylChamberSort_eq]
  change Measure.map (R ∘ S) _ = _
  rw [h,Measure.map_fst_prod,measure_univ,one_smul]

set_option maxHeartbeats 4700000 in
theorem map_crossoverConeAnalyticTiltedGaussian_chamber {T : ℝ} (hT : 0<T) (k : ℕ) :
    (ENNReal.ofReal (Real.exp (-T*ginibreWeylZeroEnergy k/2)) • stdGaussian E[k]).map
      (crossoverConeChamberFromScaledAdditive T) =
      (crossoverConeIdentityWeylChamberLaw (k := k) hT : Measure Y[k]).withDensity
        (fun x ↦ crossoverConeReciprocalWeylTilt x.val) := by
  let μ := (crossoverConeIdentityRadialHeatLaw (k := k) hT : Measure V[k])
  let a := ENNReal.ofReal (Real.exp (-T*ginibreWeylZeroEnergy k/2))
  let W := crossoverConeReciprocalWeylTilt (k := k)
  let F (x : V[k]) (i : Fin k) := (Real.sqrt T)⁻¹*x i
  let W' (x : V[k]) := W (fun i ↦ Real.sqrt T*x i)
  let R := crossoverConeChamberFromScaledAdditive (k := k) T
  let A := ginibreHermitianOrbitalReadout (k := k)
  let H := complexUnitaryHaar (Fin k)
  let D := crossoverWeylChamberSort k
  let w (x : Y[k]) := W x.val
  have hW := measurable_crossoverConeReciprocalWeylTilt k
  have hR := measurable_crossoverConeChamberFromScaledAdditive k T
  have hA := (continuous_ginibreHermitianOrbitalReadout (k := k)).measurable
  have hD := measurable_crossoverWeylChamberSort k
  have hw : Measurable w := hW.comp measurable_subtype_coe
  have hF : Measurable F := Measurable.of_eval fun i ↦ (measurable_pi_apply i).const_mul _
  have hW' : Measurable W' := hW.comp (Measurable.of_eval fun i ↦ (measurable_pi_apply i).const_mul _)
  have h := withDensity_crossoverConeIdentityRadialHeatLaw_reciprocal_scaled (k := k) hT
  change (μ.map F).withDensity W' = a • ginibreWeylGaussianLaw k at h
  have hM : (a • stdGaussian E[k]) =
      (((μ.map F).withDensity W').prod H).map A := by
    rw [h,Measure.prod_smul_left,Measure.map_smul _ hA.aemeasurable]
    exact congrArg (a • ·) (ginibreGaussianWeylOrbitalLaw_eq_stdGaussian k).symm
  change (a • stdGaussian E[k]).map R = (μ.map D).withDensity w
  rw [hM,Measure.map_map hR hA,← map_withDensity_comp_measurable μ hF hW']
  have hWeight : (fun x ↦ W' (F x)) = W := by
    funext x
    apply congrArg W
    funext i
    change Real.sqrt T*((Real.sqrt T)⁻¹*x i) = x i
    rw [← mul_assoc,mul_inv_cancel₀ (Real.sqrt_pos.mpr hT).ne',one_mul]
  rw [hWeight,← show H.map id = H from Measure.map_id,Measure.map_prod_map _ _ hF measurable_id,
    Measure.map_map (hR.comp hA) (hF.prodMap measurable_id)]
  have hAe : ∀ᵐ p : V[k] × U[k] ∂(μ.withDensity W).prod H, Injective p.1 := by
    apply (ae_map_iff measurable_fst.aemeasurable (measurableSet_crossoverWeylInjectiveSpectra k)).mp
    rw [Measure.map_fst_prod,measure_univ,one_smul]
    exact (ae_crossoverConeIdentityRadialHeatLaw_injective k hT).filter_mono
      (withDensity_absolutelyContinuous μ W).ae_le
  have hG : (R ∘ A) ∘ Prod.map F id =ᵐ[(μ.withDensity W).prod H] D ∘ Prod.fst := by
    filter_upwards [hAe] with p hp
    exact crossoverConeChamberFromScaledAdditive_orbital hT p.1 hp p.2
  rw [Measure.map_congr hG,← Measure.map_map hD measurable_fst,Measure.map_fst_prod,measure_univ,one_smul,
    ← map_withDensity_comp_measurable μ hD hw]
  congr 1
  apply withDensity_congr_ae
  filter_upwards [ae_crossoverConeIdentityRadialHeatLaw_injective k hT] with x hx
  change W x = W (D x).val
  have h := crossoverConeWeylRatio_perm x hx (Tuple.sort x)
  have hr : (crossoverConeReciprocalWeylTilt x).toReal =
    (crossoverConeReciprocalWeylTilt (x ∘ Tuple.sort x)).toReal := by
      rw [crossoverConeReciprocalWeylTilt_toReal,crossoverConeReciprocalWeylTilt_toReal,h]
  change crossoverConeReciprocalWeylTilt x =
    crossoverConeReciprocalWeylTilt (crossoverWeylChamberSort k x).val
  rw [crossoverWeylChamberSort_val hx]
  have hL := ((crossoverConeReciprocalWeylTilt_le_one x).trans_lt ENNReal.one_lt_top).ne
  have hR' := ((crossoverConeReciprocalWeylTilt_le_one (x ∘ Tuple.sort x)).trans_lt ENNReal.one_lt_top).ne
  simpa only [ENNReal.ofReal_toReal hL,ENNReal.ofReal_toReal hR'] using congrArg ENNReal.ofReal hr

theorem crossoverFreeWeylConeChamberKernel_identity_eq_heat {T : ℝ} (hT : 0<T) (k : ℕ) :
    crossoverFreeWeylConeChamberKernel k T (crossoverConeDiagonalState (0 : V[k+1])) =
      (crossoverConeIdentityWeylChamberLaw (k := k+1) hT : Measure Y[k+1]) := by
  let μ := crossoverFreeWeylConeChamberKernel k T (crossoverConeDiagonalState (0 : V[k+1]))
  let ν := (crossoverConeIdentityWeylChamberLaw (k := k+1) hT : Measure Y[k+1])
  let w (x : Y[k+1]) := crossoverConeReciprocalWeylTilt x.val
  have hw : Measurable w := (measurable_crossoverConeReciprocalWeylTilt (k+1)).comp measurable_subtype_coe
  have h : μ.withDensity w = ν.withDensity w := by
    rw [← map_crossoverConeActualTiltedLogOrbit_chamber hT k,
      crossoverConeActualTiltedLogOrbit_eq_stdGaussian hT k,
      map_crossoverConeAnalyticTiltedGaussian_chamber hT (k+1)]
  have h₀ (x : Y[k+1]) : w x ≠ 0 := (crossoverConeReciprocalWeylTilt_pos _).ne'
  have hTop (x : Y[k+1]) : w x ≠ ⊤ :=
    ((crossoverConeReciprocalWeylTilt_le_one x.val).trans_lt ENNReal.one_lt_top).ne
  have hInv (μ' : Measure Y[k+1]) := withDensity_inv_same (μ := μ') hw
    (ae_of_all _ h₀) (ae_of_all _ hTop)
  change μ = ν
  calc
    μ = (μ.withDensity w).withDensity (fun x ↦ (w x)⁻¹) := (hInv μ).symm
    _ = (ν.withDensity w).withDensity (fun x ↦ (w x)⁻¹) := by rw [h]
    _ = ν := hInv ν

theorem crossoverFreeWeylConeTerminalLaw_eq_identityHeatOrbitalLaw {T : ℝ} (hT : 0<T) (k : ℕ) :
    crossoverFreeWeylConeTerminalLaw hT k = crossoverConeIdentityHeatOrbitalLaw (k+1) hT :=
  crossoverFreeWeylConeTerminalLaw_eq_identityHeatOrbitalLaw_of_chamber hT k
    (crossoverFreeWeylConeChamberKernel_identity_eq_heat hT k)

theorem crossoverWeightedCholeskyState_mass_one {T : ℝ} (hT : 0<T) (k : ℕ) :
    crossoverWeightedCholeskyState hT k univ = 1 :=
  crossoverWeightedCholeskyState_mass_one_of_chamber hT k
    (crossoverFreeWeylConeChamberKernel_identity_eq_heat hT k)

theorem crossoverCholeskySequentialReturn_eq_heatReturn {T : ℝ} (hT : 0<T) (k : ℕ) :
    crossoverCholeskySequentialReturn hT k =
      crossoverConeContinuousRadialHeatKernel T (0 : V[k+1]) 0/crossoverConeRadialVolumeScale (k+1) :=
  (crossoverCholeskySequentialReturn_eq_heatReturn_iff_mass_one hT k).mpr
    (crossoverWeightedCholeskyState_mass_one hT k)

theorem isProbabilityMeasure_crossoverWeightedCholeskyState {T : ℝ} (hT : 0<T) (k : ℕ) :
    IsProbabilityMeasure (crossoverWeightedCholeskyState hT k) :=
  ⟨crossoverWeightedCholeskyState_mass_one hT k⟩

end NHBandPoisson
