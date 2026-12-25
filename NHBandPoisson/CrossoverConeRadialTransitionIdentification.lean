module

public import NHBandPoisson.CrossoverConeShiftedAnalyticChamber

/-! On the strict chamber the actual cone transition is the analytic
Weyl transition. The reciprocal output tilt identifies both measures
with the same shifted Hermitian Gaussian readout. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.Elementwise ProbabilityTheory

namespace NHBandPoisson

local notation "U[" k "]" => ComplexUnitary (Fin k)
local notation "V[" k "]" => Fin k → ℝ
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "Y[" k "]" => CrossoverWeylChamber k
local notation "E[" k "]" => EuclideanSpace ℝ (GinibreHermitianComponent k)

theorem map_crossoverConeChamberTiltedLogOrbit_chamber {k : ℕ} {T : ℝ}
    (hT : 0<T) (ν : Measure Y[k]) [SFinite ν] :
    (crossoverConeChamberTiltedLogOrbit T ν).map (crossoverConeChamberFromScaledAdditive T) =
      ν.withDensity (fun y ↦ crossoverConeReciprocalWeylTilt y.val) := by
  let R := crossoverConeChamberFromScaledAdditive (k := k) T
  let S := crossoverConeScaledChamberOrbitalReadout (k := k) T
  have hR := measurable_crossoverConeChamberFromScaledAdditive k T
  have hS := (continuous_crossoverConeScaledChamberOrbitalReadout k T).measurable
  have h : R ∘ S = Prod.fst := by
    funext p
    change R (S p)=p.1
    unfold R S crossoverConeScaledChamberOrbitalReadout
    rw [crossoverConeChamberFromScaledAdditive_orbital hT p.1.val p.1.property.injective p.2]
    apply Subtype.ext
    rw [crossoverWeylChamberSort_val p.1.property.injective,
      Tuple.sort_eq_refl_iff_monotone.mpr p.1.property.monotone]
    rfl
  unfold crossoverConeChamberTiltedLogOrbit
  rw [Measure.map_map hR hS,h,Measure.map_fst_prod,measure_univ,one_smul]

private theorem exists_same_ginibreHermitianOrbitalReadout_sorted {k : ℕ}
    (z : V[k]) (v : U[k]) (hz : Injective z) :
    ∃ y : V[k], ∃ u : U[k], StrictMono y ∧
      ginibreHermitianOrbitalReadout (z,v) = ginibreHermitianOrbitalReadout (y,u) := by
  let y := z ∘ Tuple.sort z
  let B := ginibreHermitianOrbitalMatrix z v
  have hY : StrictMono y := (Tuple.monotone_sort z).strictMono_of_injective
    (hz.comp (Tuple.sort z).injective)
  have hRoots (i : Fin k) : B.charpoly.eval (y i:ℂ) = 0 := by
    unfold B y
    rw [charpoly_ginibreHermitianOrbitalMatrix,Matrix.charpoly_diagonal,Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (Tuple.sort z i)) ?_
    simp only [Function.comp_apply,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_self]
  obtain ⟨u,hu⟩ := exists_ginibreUnitary_diagonalization_of_roots B
    (isHermitian_ginibreHermitianOrbitalMatrix _ _) y hY.injective hRoots
  exact ⟨y,u,hY,congrArg (fun M : Matrix (Fin k) (Fin k) ℂ ↦ WithLp.toLp 2
    (ginibreHermitianFrobeniusReadout M)) hu⟩

private theorem ae_ginibreWeylGaussianLaw_distinct (k : ℕ) :
    ∀ᵐ z ∂ginibreWeylGaussianLaw k, Injective z := by
  unfold ginibreWeylGaussianLaw
  apply (ae_withDensity_iff measurable_ginibreWeylGaussianDensity).mpr
  filter_upwards with z hz
  by_contra hz'
  have hDet : (Matrix.vandermonde z).det = 0 := by
    by_contra h
    exact hz' (Matrix.det_vandermonde_ne_zero_iff.mp h)
  exact hz (by simp [ginibreWeylGaussianDensity,ginibreWeylGaussianWeight,hDet])

theorem ae_crossoverConeAdditiveGaussianShiftWeight_chamber {k : ℕ} {T : ℝ}
    (hT : 0<T) (x : V[k]) :
    crossoverConeAdditiveGaussianShiftWeight T x =ᵐ[stdGaussian E[k]]
      (fun b ↦ crossoverConeOrbitalGaussianShiftWeight T x (crossoverConeChamberFromScaledAdditive T b).val) := by
  let R := crossoverConeChamberFromScaledAdditive (k := k) T
  let O := ginibreHermitianOrbitalReadout (k := k)
  let G := crossoverConeAdditiveGaussianShiftWeight T x
  let F (y : Y[k]) := crossoverConeOrbitalGaussianShiftWeight T x y.val
  let H := complexUnitaryHaar (Fin k)
  let ν := ginibreWeylGaussianLaw k
  have hO : Measurable O := continuous_ginibreHermitianOrbitalReadout.measurable
  have hR := measurable_crossoverConeChamberFromScaledAdditive k T
  have hG : Measurable G := measurable_crossoverConeAdditiveGaussianShiftWeight T x
  have hF : Measurable F := (measurable_crossoverConeOrbitalGaussianShiftWeight T x).comp measurable_subtype_coe
  rw [← ginibreGaussianWeylOrbitalLaw_eq_stdGaussian k]
  change ∀ᵐ b ∂(ν.prod H).map O, G b = F (R b)
  apply (ae_map_iff hO.aemeasurable (measurableSet_eq_fun hG (hF.comp hR))).mpr
  have hSome : ∀ᵐ p : V[k] × U[k] ∂ν.prod H, Injective p.1 := by
    apply (ae_map_iff measurable_fst.aemeasurable (measurableSet_crossoverWeylInjectiveSpectra k)).mp
    rw [Measure.map_fst_prod,measure_univ,one_smul]
    exact ae_ginibreWeylGaussianLaw_distinct k
  filter_upwards [hSome] with p hp
  obtain ⟨z,u,hz,hEq⟩ := exists_same_ginibreHermitianOrbitalReadout_sorted p.1 p.2 hp
  let y (i : Fin k) := Real.sqrt T*z i
  have hY : StrictMono y := fun i j hij ↦ mul_lt_mul_of_pos_left (hz hij) (Real.sqrt_pos.mpr hT)
  have hScale : (fun i ↦ (Real.sqrt T)⁻¹*y i) = z := by
    funext i
    unfold y
    rw [← mul_assoc,inv_mul_cancel₀ (Real.sqrt_pos.mpr hT).ne',one_mul]
  have hD := crossoverConeChamberFromScaledAdditive_orbital hT y hY.injective u
  rw [hScale] at hD
  have hV : (R (O (z,u))).val = y := by
    unfold R O
    rw [hD,crossoverWeylChamberSort_val hY.injective,
      Tuple.sort_eq_refl_iff_monotone.mpr hY.monotone]
    rfl
  have hW := crossoverConeAdditiveGaussianShiftWeight_orbital hT x y u
  rw [hScale] at hW
  change G (ginibreHermitianOrbitalReadout (p.1,p.2)) = F (R (ginibreHermitianOrbitalReadout (p.1,p.2)))
  rw [hEq]
  change G (O (z,u)) = crossoverConeOrbitalGaussianShiftWeight T x (R (O (z,u))).val
  rw [hV]
  exact hW

set_option maxHeartbeats 2000000 in
theorem map_crossoverConeShiftedAnalyticTiltedGaussian_chamber {k : ℕ} {T : ℝ}
    (hT : 0<T) (x : Y[k]) :
    (ENNReal.ofReal (Real.exp (-T*ginibreWeylZeroEnergy k/2)/crossoverConeWeylRatio x.val) •
      crossoverConeAdditiveGaussianFromSpectrum T x.val).map (crossoverConeChamberFromScaledAdditive T) =
      (crossoverConeWeylChamberKernel k T x).withDensity (fun y ↦ crossoverConeReciprocalWeylTilt y.val) := by
  let R := crossoverConeChamberFromScaledAdditive (k := k) T
  let γ := stdGaussian E[k]
  let ν := (crossoverConeIdentityWeylChamberLaw (k := k) hT : Measure Y[k])
  let m := ENNReal.ofReal (Real.exp (-T*ginibreWeylZeroEnergy k/2))
  let a := ENNReal.ofReal (Real.exp (-T*ginibreWeylZeroEnergy k/2)/crossoverConeWeylRatio x.val)
  let c := (ENNReal.ofReal (crossoverConeWeylRatio x.val))⁻¹
  let G := crossoverConeAdditiveGaussianShiftWeight T x.val
  let F (y : Y[k]) := crossoverConeOrbitalGaussianShiftWeight T x.val y.val
  let W (y : Y[k]) := crossoverConeReciprocalWeylTilt y.val
  let D (y : Y[k]) := crossoverConeAnalyticSourceWeight T x.val y.val
  have hR := measurable_crossoverConeChamberFromScaledAdditive k T
  have hF : Measurable F := (measurable_crossoverConeOrbitalGaussianShiftWeight T x.val).comp measurable_subtype_coe
  have hW : Measurable W := (measurable_crossoverConeReciprocalWeylTilt k).comp measurable_subtype_coe
  have hD : Measurable D := (measurable_crossoverConeAnalyticSourceWeight T x.val).comp measurable_subtype_coe
  have hAe : G =ᵐ[γ] fun b ↦ F (R b) := ae_crossoverConeAdditiveGaussianShiftWeight_chamber hT x.val
  have ha : a = m*c := by
    unfold a m c
    rw [div_eq_mul_inv,ENNReal.ofReal_mul (Real.exp_nonneg _),
      ENNReal.ofReal_inv_of_pos (crossoverConeWeylRatio_pos _)]
  have hI : (m • γ).map R = ν.withDensity W := map_crossoverConeAnalyticTiltedGaussian_chamber hT k
  rw [crossoverConeAdditiveGaussianFromSpectrum_eq_withDensity]
  change (a • γ.withDensity G).map R = (crossoverConeWeylChamberKernel k T x).withDensity W
  rw [Measure.map_smul _ hR.aemeasurable,withDensity_congr_ae hAe,
    map_withDensity_comp_measurable γ hR hF]
  calc
    _ = ((m • γ).map R).withDensity D := by
      rw [Measure.map_smul _ hR.aemeasurable,withDensity_smul_measure]
      change a • (γ.map R).withDensity F = m • (γ.map R).withDensity (c • F)
      rw [withDensity_smul _ hF,smul_smul,ha]
    _ = _ := by
      rw [hI,crossoverConeWeylChamberKernel_eq_identity_withSourceWeight hT x]
      change (ν.withDensity W).withDensity D = (ν.withDensity D).withDensity W
      rw [← withDensity_mul _ hW hD,← withDensity_mul _ hD hW,mul_comm]

theorem crossoverFreeWeylConeChamberKernel_diagonal_eq_heat {T : ℝ} (hT : 0<T) (k : ℕ)
    (x : Y[k+1]) :
    crossoverFreeWeylConeChamberKernel k T (crossoverConeDiagonalState x.val) =
      crossoverConeWeylChamberKernel (k+1) T x := by
  let P := crossoverConeDiagonalState x.val
  let μ := crossoverFreeWeylConeChamberKernel k T P
  let ν := crossoverConeWeylChamberKernel (k+1) T x
  let W (y : Y[k+1]) := crossoverConeReciprocalWeylTilt y.val
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_crossoverFreeWeylConeChamberKernel k T P
  have hW : Measurable W := (measurable_crossoverConeReciprocalWeylTilt (k+1)).comp measurable_subtype_coe
  have hEq : μ.withDensity W = ν.withDensity W := by
    rw [← map_crossoverConeChamberTiltedLogOrbit_chamber hT μ]
    change (crossoverConeTransitionTiltedLogOrbit k T P).map _ = _
    rw [crossoverConeTransitionTiltedLogOrbit_diagonal_eq_additiveGaussian hT k x.val x.property]
    exact map_crossoverConeShiftedAnalyticTiltedGaussian_chamber hT x
  have hInv (ρ : Measure Y[k+1]) := withDensity_inv_same (μ := ρ) hW
    (ae_of_all ρ fun y ↦ (crossoverConeReciprocalWeylTilt_pos y.val).ne')
    (ae_of_all ρ fun y ↦
      ((crossoverConeReciprocalWeylTilt_le_one y.val).trans_lt ENNReal.one_lt_top).ne)
  calc
    _ = (μ.withDensity W).withDensity W⁻¹ := (hInv μ).symm
    _ = (ν.withDensity W).withDensity W⁻¹ := congrArg (fun ρ : Measure Y[k+1] ↦ ρ.withDensity W⁻¹) hEq
    _ = _ := hInv ν

theorem crossoverFreeWeylConeChamberKernel_eq_heat_of_strictLogSpectrum {T : ℝ} (hT : 0<T) (k : ℕ)
    (P : P[k+1]) (hP : StrictMono (crossoverConeSortedLogSpectrum P.val)) :
    crossoverFreeWeylConeChamberKernel k T P =
      crossoverConeWeylChamberKernel (k+1) T (crossoverConeChamberReadout (k+1) P.val) := by
  rw [crossoverFreeWeylConeChamberKernel_eq_diagonal_of_unitary_invariant hT k P hP
    (map_crossoverFreeWeylConeTerminalLaw_unitary hT k)]
  exact crossoverFreeWeylConeChamberKernel_diagonal_eq_heat hT k (crossoverConeChamberReadout (k+1) P.val)

end NHBandPoisson
