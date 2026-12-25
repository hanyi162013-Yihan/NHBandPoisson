module

public import NHBandPoisson.OpenJointProjectiveLaw

/-! Replace the affine line coordinates by independent isotropic
Gaussian representatives for phase-invariant spectral tests. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators ComplexConjugate ENNReal NNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

set_option maxHeartbeats 2500000 in
theorem lintegral_openJointGaussian_referenceLineTest (hW : 0<W) (hℓ : 0<ℓ)
    (H : ℂ × JointLinePair (OpenJointScalarCount W ℓ) → ℝ≥0∞) (hH : Measurable H)
    (hPhase : ∀ z l r (a b : ℂ), ‖a‖=1 → ‖b‖=1 → H (z,a • l,b • r)=H (z,l,r)) :
    let n := OpenJointScalarCount W ℓ
    let S := openJointScalarSupport hW hℓ
    let hS := openJointScalarSupport_pivots hW hℓ
    (gaussianProjectiveChartConstant n)^2*
      (∑ j : JointSpectralLabel n, ∫⁻ x,
        jointChartUnitLineTest S hS H (jointSquareBranchInverse S j (openJointScalarEntries hW hℓ x)) ∂openSampleLaw W ℓ)=
      jointGaussianFibreConstant W S * ∫⁻ z,
        ∫⁻ p, (let L := normalizedGaussianDirection p.1
               let R := normalizedGaussianDirection p.2
               jointSpectralFibreWeight W S hS z L R*H (z,L,R))
          ∂(jointReferenceGaussian n).prod (jointReferenceGaussian n) := by
  intro n S hS
  let A := Fin n → ℂ
  let X := Fin (n+1) → ℂ
  let d := jointOffPinPairNonzero (n:=n)
  let μ := (jointReferenceGaussian n).prod (jointReferenceGaussian n)
  let c := gaussianProjectiveChartConstant n
  let L (l : A) := normalizedGaussianDirection (jointChartLine l)
  have hL : Measurable L := measurable_normalizedGaussianDirection.comp measurable_jointChartLine
  let F (z : ℂ) (p : X × X) :=
    jointSpectralFibreWeight W S hS z (normalizedGaussianDirection p.1) (normalizedGaussianDirection p.2)*
      H (z,normalizedGaussianDirection p.1,normalizedGaussianDirection p.2)
  let G (z : ℂ) (p : A × A) := d.indicator (fun q ↦ jointSpectralFibreWeight W S hS z (L q.1) (L q.2)*
    H (z,L q.1,L q.2)) p
  have hG : Measurable (fun q : ℂ × (A × A) ↦ G q.1 q.2) := by
    let f (q : ℂ × (A × A)) : ℂ × JointLinePair n := (q.1,L q.2.1,L q.2.2)
    have hf : Measurable f := measurable_fst.prodMk ((hL.comp measurable_snd.fst).prodMk (hL.comp measurable_snd.snd))
    have hD : MeasurableSet (Prod.snd ⁻¹' d : Set (ℂ × (A × A))) :=
      measurable_snd measurableSet_jointOffPinPairNonzero
    have h := (((measurable_jointSpectralFibreWeight W S hS).comp hf).mul (hH.comp hf)).indicator hD
    convert h using 1
    funext q
    by_cases hq : q.2∈d
    · have hq' : q∈(Prod.snd ⁻¹' d : Set (ℂ × (A × A))) := hq
      simp [G,hq,hq',f]
    · have hq' : q∉(Prod.snd ⁻¹' d : Set (ℂ × (A × A))) := hq
      simp [G,hq,hq']
  have hE (z : ℂ) : (∫⁻ p,F z p ∂μ)=c^2*
       ∫⁻ p : A × A,jointProjectiveVolumeWeight p.1*jointProjectiveVolumeWeight p.2*G z p := by
    have h := lintegral_jointProjectivePair (F:=G z) (hG.comp (measurable_const.prodMk measurable_id))
    refine (lintegral_congr_ae ?_).trans h
    filter_upwards [ae_jointReferenceGaussianPair_coords_ne_zero (n:=n)] with p hp
    let a : ℂ := (p.1 (Fin.last n))⁻¹
    let b : ℂ := (p.2 (Fin.last n))⁻¹
    let L₀ := normalizedGaussianDirection p.1
    let R₀ := normalizedGaussianDirection p.2
    let c₁ : ℂ := (‖a‖:ℂ)⁻¹*a
    let c₂ : ℂ := (‖b‖:ℂ)⁻¹*b
    have ha : a≠0 := inv_ne_zero (hp.1 (Fin.last n))
    have hb : b≠0 := inv_ne_zero (hp.2 (Fin.last n))
    have hC : (jointGaussianProjectiveCoordinates p.1,jointGaussianProjectiveCoordinates p.2)∈d := by
      refine ⟨?_,?_⟩ <;> intro j
      · exact div_ne_zero (hp.1 j.castSucc) (hp.1 (Fin.last n))
      · exact div_ne_zero (hp.2 j.castSucc) (hp.2 (Fin.last n))
    have h₁ : L (jointGaussianProjectiveCoordinates p.1)=c₁ • L₀ := by
      unfold L
      rw [jointChartLine_jointGaussianProjectiveCoordinates _ (hp.1 (Fin.last n)),
        normalizedGaussianDirection_smul_ne_zero ha]
    have h₂ : L (jointGaussianProjectiveCoordinates p.2)=c₂ • R₀ := by
      unfold L
      rw [jointChartLine_jointGaussianProjectiveCoordinates _ (hp.2 (Fin.last n)),
        normalizedGaussianDirection_smul_ne_zero hb]
    unfold G
    rw [Set.indicator_of_mem hC]
    change F z p=jointSpectralFibreWeight W S hS z (L (jointGaussianProjectiveCoordinates p.1))
      (L (jointGaussianProjectiveCoordinates p.2))*H (z,L (jointGaussianProjectiveCoordinates p.1),
        L (jointGaussianProjectiveCoordinates p.2))
    rw [h₁,h₂,jointSpectralFibreWeight_unit_smul W S hS z L₀ R₀
      (fun j ↦ normalizedGaussianDirection_apply_ne_zero _ _ (hp.1 j))
      (fun j ↦ normalizedGaussianDirection_apply_ne_zero _ _ (hp.2 j))
      (norm_normalizedGaussianDirection_phase ha) (norm_normalizedGaussianDirection_phase hb),
      hPhase z L₀ R₀ c₁ c₂ (norm_normalizedGaussianDirection_phase ha) (norm_normalizedGaussianDirection_phase hb)]
  rw [lintegral_openJointGaussian_chartLineTest hW hℓ H hH]
  let T (z : ℂ) := ∫⁻ p : A × A,jointProjectiveVolumeWeight p.1*jointProjectiveVolumeWeight p.2*G z p
  have hT : Measurable T := by
    have hd : Measurable (jointProjectiveVolumeWeight (n:=n)) := measurable_jointProjectiveVolumeWeight
    exact (((hd.comp measurable_snd.fst).mul (hd.comp measurable_snd.snd)).mul hG).lintegral_prod_right'
  change c^2*(jointGaussianFibreConstant W S*(∫⁻ z,T z))=
    jointGaussianFibreConstant W S*(∫⁻ z,∫⁻ p,F z p ∂μ)
  simp_rw [hE]
  rw [lintegral_const_mul _ hT]
  ac_rfl

end NHBandPoisson
