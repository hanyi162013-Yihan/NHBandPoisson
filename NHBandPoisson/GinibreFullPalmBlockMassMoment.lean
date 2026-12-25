module

public import NHBandPoisson.GinibreConditionalHaarFormMoment
public import NHBandPoisson.GinibreRankOneMassPalmMoment
public import NHBandPoisson.GinibreEigenlineWindowMassMoment
public import NHBandPoisson.GinibreRankOneFullHaarPalm

/-! The full projector Palm law retains the mass moments of its
physical block-mass coordinate law. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem blockMass_ginibreVectorOfBlockMass {L W : ℕ}
    (m : Fin L→ℝ) (hm : ∀ i,0≤m i) (u : Fin L→Fin W→ℂ) (hu : ∀ i,directionLengthSq (u i)=1)
    (i : Fin L) :
    blockMass (ginibreVectorOfBlockMass m u).ofLp i=m i := by
  unfold blockMass
  change (∑ j : Fin W,‖(Real.sqrt (m i):ℂ)*u i j‖^2)=_
  simp_rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hm i),← Finset.mul_sum]
  change m i*directionLengthSq (u i)=_
  rw [hu i,mul_one]

theorem ginibreEigenlineBlockMassDeviation_fromBlockDirections {l W : ℕ}
    (a : ℂ) (m : Fin (l+1)→ℝ) (hm : ∀ i,0≤m i) (u : Fin (l+1)→Fin W→ℂ) (hu : ∀ i,directionLengthSq (u i)=1) :
    ginibreEigenlineBlockMassDeviation (ginibreEigenlineFromBlockDirections ((a,m),u)).2=
      ginibrePhysicalBlockMassDeviation l m := by
  unfold ginibreEigenlineBlockMassDeviation ginibrePhysicalBlockMassDeviation
  congr 1
  funext i
  change ((l+1:ℕ):ℝ)*markedBlockMass (lineProjector (ginibreVectorOfBlockMass m u).ofLp) i-1=_
  rw [markedBlockMass_lineProjector,blockMass_ginibreVectorOfBlockMass m hm u hu i,Nat.cast_succ]

theorem lintegral_ginibreRankOneFullHaarPalm_mass_pow {l n m : ℕ}
    (d : (Fin 1⊕Fin m)≃Site (1+n) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d)) (a : ℂ) (p : ℕ) :
    (∫⁻ x,ENNReal.ofReal (ginibreEigenlineBlockMassDeviation x.2 ^ p) ∂ginibreRankOneFullHaarPalm d q a)=
      ∫⁻ y,ENNReal.ofReal (ginibrePhysicalBlockMassDeviation l y ^ p) ∂ginibreRankOneHaarMassPalm d q a := by
  let f (x : EigenpairMark (1+n) (l+1)) := ENNReal.ofReal (ginibreEigenlineBlockMassDeviation x.2 ^ p)
  let κ := Measure.pi (fun _ : Fin (l+1) ↦ kernelSphereLaw (Fin (1+n)))
  have hf : Measurable f := ((measurable_ginibreEigenlineBlockMassDeviation.comp measurable_snd).pow_const _).ennreal_ofReal
  change (∫⁻ x,f x ∂ginibreRankOneFullHaarPalm d q a)=_
  rw [lintegral_ginibreRankOneFullHaarPalm d q a f hf]
  apply lintegral_congr_ae
  filter_upwards [ae_ginibreRankOneHaarMassPalm_simplex d q a] with y hy
  let C := ENNReal.ofReal (ginibrePhysicalBlockMassDeviation l y ^ p)
  change (∫⁻ u,f (ginibreEigenlineFromBlockDirections ((a,y),u)) ∂κ)=C
  have hConst : (∫⁻ _ : Fin (l+1)→Fin (1+n)→ℂ,C ∂κ)=C :=
    (lintegral_const C).trans (by rw [measure_univ,mul_one])
  rw [← hConst]
  apply lintegral_congr_ae
  filter_upwards [ae_ginibreHaarBlockDirections_unit (W:=1+n) (L:=l+1) (by omega)] with u hu
  change ENNReal.ofReal (ginibreEigenlineBlockMassDeviation (ginibreEigenlineFromBlockDirections ((a,y),u)).2 ^ p)=C
  rw [ginibreEigenlineBlockMassDeviation_fromBlockDirections a y (fun i ↦ (hy.1 i).le) u hu]

end NHBandPoisson
