module

public import NHBandPoisson.CrossoverCompactAngularDefectMass
public import NHBandPoisson.CrossoverCompactClosedAngularPressure
public import NHBandPoisson.GinibreClosedAngularHeatLikelihoodMeasure
public import NHBandPoisson.CrossoverAngularPairQuarticBound

/-! On the retained angular chart the exact absolute ordinary determinant
is a pushforward of the positive compact heat likelihood. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped BigOperators ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "Ω[" k "," l "]" => (J[l] → G[k])
local notation "V[" k "," l "]" => (J[l] × (Fin k × Fin k) → ℝ)

theorem crossoverCompactAngularSiteOfIncrements_productExponential {k l : ℕ}
    (v : V[k+1,l]) (i : J[l]) :
    crossoverCompactAngularSiteOfIncrements (ginibreProductExponential v) i =
      ginibreOrdinaryAngularSiteMatrix
        (ginibreCyclicCoordinateMatrix v ((finRotate (l+1)).symm i)) (ginibreCyclicCoordinateMatrix v i) := by
  let P := ginibreProductExponential v
  let X := ginibreCyclicCoordinateMatrix v
  have hInv : ((P i)⁻¹).val = ginibreMatrixExponential ((-Complex.I) • X i) := by
    have h := Matrix.inv_eq_right_inv (Unitary.mul_star_self_of_mem (P i).property)
    change (P i).val⁻¹ = ((P i)⁻¹).val at h
    rw [← h]
    change (ginibreMatrixExponential (Complex.I • X i))⁻¹ = _
    rw [ginibreMatrixExponential_nonsing_inv,neg_smul]
  unfold crossoverCompactAngularSiteOfIncrements ginibreOrdinaryAngularSiteMatrix ginibreAngularExponentialDeviation
  change 1+(1/3:ℂ) • ((P ((finRotate (l+1)).symm i)).val-1+((P i)⁻¹).val-1) = _
  have hPrev : (P ((finRotate (l+1)).symm i)).val =
      ginibreMatrixExponential (Complex.I • X ((finRotate (l+1)).symm i)) := rfl
  rw [hInv,hPrev,add_sub_assoc]

set_option maxHeartbeats 7200000 in
theorem exists_crossoverSpatialAngularAbsoluteTransport (k : ℕ) {RMax : ℝ} (hRMax : 0 < RMax) :
    ∃ R : ℝ, 0 < R ∧ R ≤ RMax ∧
    ∀ (l W : ℕ), k+1 ≤ W → ∀ {t ε : ℝ}, 0 < t →
      let p := (finRotate (l+1)).symm
      let a := ginibreAngularIncrementWeight 0
      let T := ginibreCyclicCoordinateTransfer (k:=k+1) p a (1-a)
      let E := @ginibreProductExponential (k+1) J[l] _
      let S := ginibreCyclicTransferDomain (k:=k+1) (J:=J[l]) R
      let μ := ginibreClosedHaarIncrementMeasure (k+1) l
      let ν := ginibreSpectralHeatBridge (k+1) t l
      ∀ (ζ : G[k+1] → M[k+1]) (X : Ω[k+1,l] → V[k+1,l]),
        Measurable ζ → Measurable X → (∀ u,(ζ u).IsHermitian) →
        (∀ u, ginibreAngularStepEnergy u < ε → ginibreMatrixExponential (Complex.I • ζ u) = u.val) →
        (∀ u i, ‖ginibreCyclicCoordinateMatrix (X u) i‖ ≤ R/2) →
        (∀ u,T (X u) = ginibreCyclicCoordinateEncode (ζ ∘ u)) →
        (∀ u,ginibreCyclicIncrementTransfer p a (1-a) (ginibreCyclicCoordinateMatrix (X u)) = ζ ∘ u) →
        ∀ (cut : Ω[k+1,l] → ℝ), Continuous cut → (∀ u,0 ≤ cut u) →
        (∀ u,(∃ i, ε ≤ ginibreAngularStepEnergy (u i)) → cut u = 0) →
        (∀ u,cut u ≠ 0 → 0 < crossoverCompactCyclicHaarJacobian 0 (X u) ∧
          ∀ i, 0 < ginibreUnitaryHeatReal (k+1) t (u i)) →
        let D := crossoverCompactCyclicLinearJacobian (k+1) l 0 *
          (ginibreHeatGaussianPrefactor (k+1) t)^(l+1)
        let L (u : Ω[k+1,l]) := crossoverCompactChartLogAmplitude t W 0 (X u) (ζ ∘ u) u
        ∃ f : Ω[k+1,l] → ℝ, Continuous f ∧ f.support ⊆ E '' S ∧
          (∀ v ∈ S, f (E v) = cut (E (T v)) *
            (∏ i, ‖(crossoverCompactAngularSiteOfIncrements (E v) i).det‖^(W-(k+1)))) ∧
          μ.withDensity (fun u ↦ ENNReal.ofReal (f u)) =
            (ginibreSpectralHeatKernel (k+1) ((l+1:ℝ)*t) 1 * ENNReal.ofReal D⁻¹) •
              (ν.withDensity (ginibreAngularAbsoluteLikelihood cut L)).map (E ∘ X) := by
  obtain ⟨b,hb,Hexp⟩ := exists_exp_ginibreCyclicOrdinaryAngularAction_eq (k+1)
  obtain ⟨R,hR,hRb,H⟩ := exists_ginibreClosedAngularAbsoluteTransport (k+1) (Nat.succ_pos k)
    (qMax:=0) le_rfl zero_lt_one (lt_min hRMax hb)
  refine ⟨R,hR,hRb.trans (min_le_left _ _),?_⟩
  intro l W hW t ε ht p a T E S μ ν ζ X hζ hX hHerm hLog hSize hTr hTransfer cut hcut hCut hZero hPos D L
  let ξ (u : Ω[k+1,l]) := ginibreCyclicCoordinateMatrix (X u)
  have hξ (u : Ω[k+1,l]) (i : J[l]) : (ξ u i).IsHermitian :=
    isHermitian_ginibreCyclicCoordinateMatrix (X u) i
  have hξm : Measurable ξ := by
    apply measurable_pi_iff.mpr
    intro i
    apply Measurable.of_eval
    intro j
    apply Measurable.of_eval
    intro h
    have hC : Continuous (fun v : V[k+1,l] ↦ ginibreCyclicCoordinateMatrix v i j h) :=
      (continuous_apply h).comp ((continuous_apply j).comp ((ginibreHermitianCoordinateMap (k+1)).continuous.comp
        (ginibreAngularCoordinateSlice (k+1) i).continuous))
    exact hC.measurable.comp hX
  have hEncode (u : Ω[k+1,l]) : ginibreCyclicCoordinateEncode (ξ u) = X u :=
    ginibreCyclicCoordinateEncode_matrix (X u)
  obtain ⟨f,hf,hfSupport,hfOn,hg,hMap⟩ := H l 0 ⟨le_rfl,le_rfl⟩ ε ζ hHerm hLog ξ hξm
    (fun u i ↦ ⟨hξ u i,hSize u i⟩) hTransfer W cut hcut hCut hZero
  refine ⟨f,hf,hfSupport,?_,?_⟩
  · intro v hv
    rw [hfOn v hv]
    congr 1
    rw [← Complex.norm_exp, Hexp p W hW 0 _ (fun i ↦ (hv i).trans (hRb.trans (min_le_right _ _)))]
    simp only [Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,mul_one,norm_prod,norm_pow]
    unfold E
    simp only [crossoverCompactAngularSiteOfIncrements_productExponential,p]
  · let A (u : Ω[k+1,l]) := ginibreCyclicOrdinaryAngularAction p W 0 (ξ u)
    let J (u : Ω[k+1,l]) := crossoverCompactCyclicHaarJacobian 0 (X u)
    have hLogMeas : Measurable L := measurable_crossoverCompactChartLogAmplitude_comp
      t W 0 X (fun u ↦ ζ ∘ u) id hX (measurable_pi_iff.mpr fun i ↦ hζ.comp (measurable_pi_apply i))
      measurable_id hTr
    have hHeat := ginibreClosedHaarAbsoluteAngular_eq_spectralHeatLikelihood ht
      (crossoverCompactCyclicLinearJacobian_pos (k:=k+1) (l:=l) le_rfl zero_lt_one)
      cut hcut.measurable A J (fun u ↦ ζ ∘ u)
      (fun u hu ↦ (hPos u hu).1) (fun u hu ↦ (hPos u hu).2)
      (by simpa only [L,crossoverCompactChartLogAmplitude_eq_heatRealError] using hLogMeas)
    simp only [hEncode] at hMap
    change (μ.withDensity (fun u ↦ ENNReal.ofReal (cut u*Real.exp (A u).re/J u))).map (E ∘ X) =
      μ.withDensity (fun u ↦ ENNReal.ofReal (f u)) at hMap
    have hHeat' : μ.withDensity (fun u ↦ ENNReal.ofReal (cut u*Real.exp (A u).re/J u)) =
        (ginibreSpectralHeatKernel (k+1) ((l+1:ℝ)*t) 1 * ENNReal.ofReal D⁻¹) •
          ν.withDensity (ginibreAngularAbsoluteLikelihood cut L) := hHeat
    rw [← hMap,hHeat',Measure.map_smul _ (continuous_ginibreProductExponential.measurable.comp hX).aemeasurable]

end NHBandPoisson
