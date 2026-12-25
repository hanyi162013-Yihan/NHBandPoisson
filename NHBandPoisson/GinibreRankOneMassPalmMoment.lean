module

public import NHBandPoisson.GinibreRankOneMassPalm

/-! The wide-band Palm moment estimate in physical mass coordinates. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

def ginibrePhysicalBlockMassDeviation (l : ℕ) (m : Fin (l+1)→ℝ) : ℝ :=
  ‖fun i ↦ (l+1:ℝ)*m i-1‖

theorem measurable_ginibrePhysicalBlockMassDeviation (l : ℕ) :
    Measurable (ginibrePhysicalBlockMassDeviation l) :=
  (measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).const_mul _).sub_const _).norm

theorem lintegral_ginibrePhysicalBlockMassDeviation_pow_eq_lattice {l n m : ℕ}
    (d : (Fin 1⊕Fin m)≃Site (1+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d)) (a : ℂ) (r : ℕ) :
    (∫⁻ x,ENNReal.ofReal (ginibrePhysicalBlockMassDeviation l x ^ r) ∂ginibreRankOneHaarMassPalm d p a)=
      ∫⁻ x,ENNReal.ofReal (ginibreRankOneLatticeMassDeviation l x ^ r) ∂crossoverRankOneHaarLatticePalmMeasure d p a := by
  let g (x : C(unitInterval,ℝ)) := ENNReal.ofReal (ginibreRankOneLatticeMassDeviation l x ^ r)
  have hg : Measurable g := ((measurable_ginibreRankOneLatticeMassDeviation l).pow_const r).ennreal_ofReal
  change _=∫⁻ x,g x ∂crossoverRankOneHaarLatticePalmMeasure d p a
  rw [← map_ginibreRankOneHaarMassPalm_eq_lattice,lintegral_map hg measurable_crossoverRankOneLatticeProfileOfMasses]
  apply lintegral_congr_ae
  filter_upwards [ae_ginibreRankOneHaarMassPalm_simplex d p a] with x hx
  have he : ginibreRankOneLatticeMassDeviation l (crossoverRankOneLatticeProfileOfMasses x)=
      ginibrePhysicalBlockMassDeviation l x := by
    unfold ginibreRankOneLatticeMassDeviation ginibrePhysicalBlockMassDeviation
    congr 1
    funext i
    rw [crossoverRankOneLatticeProfileOfMasses_at_site x hx.1 hx.2]
  change _=ENNReal.ofReal (ginibreRankOneLatticeMassDeviation l (crossoverRankOneLatticeProfileOfMasses x)^r)
  rw [he]

theorem exists_ginibreRankOneHaarMassPalm_moment_le {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (r : ℕ) :
    ∃ (W₀ : ℕ) (η : ℝ) (C : ℝ≥0∞),0<η ∧ C≠⊤ ∧
      ∀ {l n : ℕ},3≤l+1 → W₀≤1+n → (l+1:ℝ)/(1+n:ℕ)≤η → ∀ a : ℂ,a∈bulk δ →
      let d := crossoverRankOneRingLayout l n
      let p := schurFlagRingPivots d (by omega : 1≤1+n)
      IsProbabilityMeasure (ginibreRankOneHaarMassPalm d p a) ∧
        (∫⁻ x,ENNReal.ofReal (ginibrePhysicalBlockMassDeviation l x ^ r) ∂ginibreRankOneHaarMassPalm d p a)≤
          C*ENNReal.ofReal ((Real.sqrt ((l+1:ℝ)/(1+n:ℕ)))^r) := by
  obtain ⟨W₀,η,C,hη,hC,H⟩ := exists_ginibreRankOnePalmBlockMassMoment hδ hδ' r
  refine ⟨W₀,η,C,hη,hC,?_⟩
  intro l n hL hW hRatio a ha d p
  obtain ⟨hμ,hM⟩ := H hL hW hRatio a ha
  constructor
  · apply (Measure.isProbabilityMeasure_map_iff measurable_crossoverRankOneLatticeProfileOfMasses.aemeasurable).mp
    rw [map_ginibreRankOneHaarMassPalm_eq_lattice]
    exact hμ
  · rw [lintegral_ginibrePhysicalBlockMassDeviation_pow_eq_lattice]
    exact hM

end NHBandPoisson
