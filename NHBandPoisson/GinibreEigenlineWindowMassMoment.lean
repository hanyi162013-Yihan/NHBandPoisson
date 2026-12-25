module

public import NHBandPoisson.GinibreRankOnePalmWindowMoment
public import NHBandPoisson.LeftEigenlineKernel

/-! The bulk-window estimate applies to the physical block masses of
the right and left eigenlines. Reflection gives the left bound. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

def ginibreEigenlineBlockMassDeviation {W L : ℕ} (P : BandMatrix W L) : ℝ :=
  ‖fun i : Fin L ↦ (L:ℝ)*markedBlockMass P i-1‖

theorem measurable_ginibreEigenlineBlockMassDeviation {W L : ℕ} :
    Measurable (ginibreEigenlineBlockMassDeviation (W:=W) (L:=L)) := by
  apply Measurable.norm
  exact measurable_pi_iff.mpr fun i ↦ ((continuous_markedBlockMass i).measurable.const_mul _).sub_const _

theorem ae_ginibreRankOneEigenlineProfileDeviation_eq (l n : ℕ) :
    ∀ᵐ A : BandMatrix (1+n) (l+1) ∂matrixLaw (1+n) (l+1),∀ j : BandEigenvalueIndex (1+n) (l+1),
      ginibreRankOneLatticeMassDeviation l (crossoverRankOneLatticeProfileOfMasses
        (markedBlockMass (orderedRightLine A j)))=ginibreEigenlineBlockMassDeviation (orderedRightLine A j) := by
  filter_upwards [ae_crossoverRankOneLatticeProfileOfEigenline_at_site l n] with A hA j
  unfold ginibreRankOneLatticeMassDeviation ginibreEigenlineBlockMassDeviation
  congr 1
  funext i
  rw [hA j i,Nat.cast_succ]

set_option maxHeartbeats 8200000 in
theorem exists_lintegral_ginibreBulkWindowEigenlineMassMoment_le {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (m : ℕ) :
    ∃ (W₀ : ℕ) (η : ℝ) (C : ℝ≥0∞),0<η ∧ C≠⊤ ∧
      ∀ {l n : ℕ},3≤l+1 → W₀≤1+n → (l+1:ℝ)/(1+n:ℕ)≤η →
      ∀ B : Set ℂ,MeasurableSet B → B⊆bulk δ →
      let W := 1+n
      let N := W*(l+1)
      let f (p : EigenpairMark W (l+1)) :=
        B.indicator (fun _ ↦ ENNReal.ofReal (ginibreEigenlineBlockMassDeviation p.2^m)) p.1
      let D := (volume B*ENNReal.ofReal (N:ℝ))*(C*ENNReal.ofReal ((Real.sqrt ((l+1:ℝ)/W))^m))
      (∫⁻ p,f p ∂rightEigenpairCountingMeasure W (l+1))≤D ∧
      (∫⁻ p,f p ∂leftEigenpairCountingMeasure W (l+1))≤D := by
  obtain ⟨W₀,η,C,hη,hC,H⟩ := exists_lintegral_ginibreRankOneBulkWindowMassMoment_le hδ hδ' m
  refine ⟨W₀,η,C,hη,hC,?_⟩
  intro l n hL hW hRatio B hB hBulk W N f D
  let g (p : EigenpairMark W (l+1)) := ENNReal.ofReal (ginibreEigenlineBlockMassDeviation p.2^m)
  have hg : Measurable g := (((measurable_ginibreEigenlineBlockMassDeviation.comp measurable_snd).pow_const _)).ennreal_ofReal
  have hF (S : Set ℂ) (hS : MeasurableSet S) :
      Measurable (fun p : EigenpairMark W (l+1) ↦ S.indicator (fun _ ↦ g p) p.1) :=
    hg.indicator (measurable_fst hS)
  have hRight (S : Set ℂ) (hS : MeasurableSet S) (hSBulk : S⊆bulk δ) :
      (∫⁻ p, S.indicator (fun _ ↦ g p) p.1 ∂rightEigenpairCountingMeasure W (l+1))≤
        (volume S*ENNReal.ofReal (N:ℝ))*(C*ENNReal.ofReal ((Real.sqrt ((l+1:ℝ)/W))^m)) := by
    let F (p : EigenpairMark W (l+1)) := S.indicator (fun _ ↦ g p) p.1
    have h := H hL hW hRatio S hS hSBulk
    have hE : (∫⁻ p,F p ∂rightEigenpairCountingMeasure W (l+1))=
        ∫⁻ A : BandMatrix W (l+1),∑ j : BandEigenvalueIndex W (l+1),F (indexedRightEigenpair j A)
          ∂matrixLaw W (l+1) := by
      unfold rightEigenpairCountingMeasure
      rw [lintegral_finsetSum_measure]
      have hMap (j : BandEigenvalueIndex W (l+1)) : (∫⁻ p,F p ∂(matrixLaw W (l+1)).map (indexedRightEigenpair j))=
          ∫⁻ A,F (indexedRightEigenpair j A) ∂matrixLaw W (l+1) :=
        lintegral_map (hF S hS) (measurable_indexedRightEigenpair j)
      simp_rw [hMap]
      exact (lintegral_finsetSum _ fun j _ ↦ (hF S hS).comp (measurable_indexedRightEigenpair j)).symm
    rw [hE]
    refine (lintegral_congr_ae ?_).trans_le h
    filter_upwards [ae_ginibreRankOneEigenlineProfileDeviation_eq l n] with A hA
    apply Finset.sum_congr rfl
    intro j _
    unfold F g indexedRightEigenpair
    rw [hA j]
  refine ⟨hRight B hB hBulk,?_⟩
  let S := Complex.conjCLE ⁻¹' B
  have hS : MeasurableSet S := Complex.conjCLE.continuous.measurable hB
  have hSBulk : S⊆bulk δ := by
    intro z hz
    have h := hBulk hz
    change ‖Complex.conjCLE z‖^2≤1-δ at h
    change ‖z‖^2≤1-δ
    simpa only [Complex.conjCLE_apply,Complex.norm_conj] using h
  have hVol : volume S=volume B := by
    change volume (Complex.conjLIE ⁻¹' B)=volume B
    rw [← Measure.map_apply Complex.conjLIE.continuous.measurable hB,Complex.conjLIE.measurePreserving.map_eq]
  rw [leftEigenpairCountingMeasure_eq_map,lintegral_map (hF B hB) measurable_conjugateSpectralMark]
  change (∫⁻ p,S.indicator (fun _ ↦ g p) p.1 ∂rightEigenpairCountingMeasure W (l+1))≤_
  exact (hRight S hS hSBulk).trans_eq (by rw [hVol])

end NHBandPoisson
