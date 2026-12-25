module

public import NHBandPoisson.OpenJointRegularReferenceBound
public import NHBandPoisson.LemmaEightTwo

/-! Disintegrate the marked Gaussian reference fiber into its two mass
profiles and the relative angles. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal ComplexConjugate BigOperators

namespace NHBandPoisson

variable {W n : ℕ}

/-- Reindex two unit reference lines and take their masses and within-block angles. -/
noncomputable def openJointMassAngle (hW : 0<W+2)
    (l r : Fin (OpenJointScalarCount (W+2) (n+1)+1) → ℂ) :
    PathMassPair n × (Fin (n+1) → ℂ) :=
  let e := openJointScalarSiteEquiv (W+2) (n+1) hW (Nat.succ_pos n)
  ((blockMass (l ∘ e.symm),blockMass (r ∘ e.symm)),
    pathPhaseBlockAngles (fun i ↦ conj (l (e.symm i))) (r ∘ e.symm))

set_option maxHeartbeats 600000 in
theorem measurable_openJointMassAngle (hW : 0<W+2) :
    Measurable (fun p : JointLinePair (OpenJointScalarCount (W+2) (n+1)) ↦ openJointMassAngle hW p.1 p.2) := by
  let e := openJointScalarSiteEquiv (W+2) (n+1) hW (Nat.succ_pos n)
  let J := JointLinePair (OpenJointScalarCount (W+2) (n+1))
  let r (p : J) : BandVector (W+2) (n+1) := p.2 ∘ e.symm
  let l (p : J) : BandVector (W+2) (n+1) := fun i ↦ conj (p.1 (e.symm i))
  have hR : Measurable r :=
    measurable_pi_iff.mpr (fun i ↦ (measurable_pi_apply (e.symm i)).comp measurable_snd)
  have hC : Measurable l :=
    measurable_pi_iff.mpr (fun i ↦ (Complex.continuous_conj.measurable.comp
      ((measurable_pi_apply (e.symm i)).comp measurable_fst)))
  let m : J → PathMassPair n := fun p ↦ (openJointRightProfile hW p.1,openJointRightProfile hW p.2)
  let a : J → (Fin (n+1) → ℂ) := fun p ↦ pathPhaseBlockAngles
    (fun i ↦ conj (p.1 (e.symm i))) (p.2 ∘ e.symm)
  have hm₀ : Measurable (openJointRightProfile (n:=n) hW) := measurable_openJointRightProfile hW
  have hm : Measurable m := (hm₀.comp measurable_fst).prodMk (hm₀.comp measurable_snd)
  have ha : Measurable a := by
    apply measurable_pi_iff.mpr
    intro j
    let b (v : BandVector (W+2) (n+1)) : Fin (W+2) → ℂ := fun i ↦ v (j,i)
    let D (v : BandVector (W+2) (n+1)) : Fin (W+2) → ℂ := pathPhaseBlockDirection v j
    have hb : Measurable b := measurable_pi_iff.mpr (fun i ↦ measurable_pi_apply (j,i))
    have hD : Measurable D := measurable_normalizedGaussianDirection.comp hb
    let L := D ∘ l
    let R := D ∘ r
    have hL : Measurable L := hD.comp hC
    have hR' : Measurable R := hD.comp hR
    change Measurable (fun p ↦ ∑ i,conj (L p i)*R p i)
    exact Finset.measurable_sum _ fun i _ ↦
      (Complex.continuous_conj.measurable.comp ((measurable_pi_apply i).comp hL)).mul
        ((measurable_pi_apply i).comp hR')
  change Measurable (fun p ↦ (m p,a p))
  exact hm.prodMk ha

set_option maxHeartbeats 2600000 in
theorem lintegral_openJointMarkedReference_massAngle (W n : ℕ) (z : ℂ)
    {F : PathMassPair n × (Fin (n+1) → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    let hW : 0<W+2 := by omega
    let k := OpenJointScalarCount (W+2) (n+1)
    let S := openJointScalarSupport hW (Nat.succ_pos n)
    let hS := openJointScalarSupport_pivots hW (Nat.succ_pos n)
    let μ := (jointReferenceGaussian k).prod (jointReferenceGaussian k)
    let L (p : JointLinePair k) := normalizedGaussianDirection p.1
    let R (p : JointLinePair k) := normalizedGaussianDirection p.2
    let m := pathPhaseRawMassLaw W n
    let α := pathPhaseAnglePi W n
    (∫⁻ p,jointSpectralFibreWeight (W+2) S hS z (L p) (R p)*
      (jointProjectiveLineMark (W+2) S (L p) (R p)*F (openJointMassAngle hW (L p) (R p))) ∂μ)=
      ∫⁻ q : PathMassPair n,∫⁻ w,
        let u := pathPhaseNormalizedMassProfile q.1
        let t := pathPhaseNormalizedMassProfile q.2
        pathPhaseProfileFibreFactor W u t*(pathPhaseAngleFibre W u t z w*F ((u,t),w)) ∂α ∂(m.prod m) := by
  intro hW k S hS μ L R m α
  let ν := (m.prod m).prod α
  let reindex := openJointGaussianSiteReindex (n:=n) hW
  let site (p : JointLinePair k) := (reindex p.1,reindex p.2)
  let coords (p : JointLinePair k) :=
    ((blockMass (site p).1,blockMass (site p).2),pathPhaseRawReferenceAngles (site p).1 (site p).2)
  let u (q : PathMassPair n × (Fin (n+1) → ℂ)) := pathPhaseNormalizedMassProfile q.1.1
  let t (q : PathMassPair n × (Fin (n+1) → ℂ)) := pathPhaseNormalizedMassProfile q.1.2
  let G (q : PathMassPair n × (Fin (n+1) → ℂ)) :=
    pathPhaseProfileFibreFactor W (u q) (t q)*(pathPhaseAngleFibre W (u q) (t q) z q.2*F ((u q,t q),q.2))
  have hu : Measurable u := measurable_pathPhaseNormalizedMassProfile.comp measurable_fst.fst
  have ht : Measurable t := measurable_pathPhaseNormalizedMassProfile.comp measurable_fst.snd
  have hG : Measurable G := (measurable_pathPhaseProfileFibreFactor_comp W hu ht).mul
    ((measurable_pathPhaseAngleFibre_comp W hu ht measurable_const measurable_snd).mul
      (hF.comp ((hu.prodMk ht).prodMk measurable_snd)))
  have hsite : MeasurePreserving site μ ((pathPhaseSiteReferenceGaussian W n).prod
      (pathPhaseSiteReferenceGaussian W n)) :=
    (measurePreserving_openJointGaussianSiteReindex (n:=n) hW).prod
      (measurePreserving_openJointGaussianSiteReindex (n:=n) hW)
  have hcoord : MeasurePreserving coords μ ν :=
    (measurePreserving_pathPhaseRawReference_masses_angles W n).comp hsite
  have hwA : ∀ᵐ p ∂μ, ∀ j,‖(coords p).2 j‖<1 := by
    have h : ∀ᵐ q ∂μ.map site,∀ j,‖pathPhaseRawReferenceAngles q.1 q.2 j‖<1 := by
      rw [hsite.map_eq]
      exact pathPhaseBlockReference_raw_norm_lt_one W n
    exact ae_of_ae_map hsite.measurable.aemeasurable h
  have hPoint : ∀ᵐ p ∂μ,
      jointSpectralFibreWeight (W+2) S hS z (L p) (R p)*
        (jointProjectiveLineMark (W+2) S (L p) (R p)*F (openJointMassAngle hW (L p) (R p)))=
      G (coords p) := by
    filter_upwards [ae_jointReferenceGaussianPair_coords_ne_zero (n:=k),
      ae_jointReferenceGaussianPair_overlap_ne_zero (n:=k),hwA] with p hp ho hw
    let e := openJointScalarSiteEquiv (W+2) (n+1) hW (Nat.succ_pos n)
    let l₀ := (site p).1
    let r₀ := (site p).2
    let l := L p
    let r := R p
    have hl (i : Fin (k+1)) : l i≠0 := normalizedGaussianDirection_apply_ne_zero _ _ (hp.1 i)
    have hr (i : Fin (k+1)) : r i≠0 := normalizedGaussianDirection_apply_ne_zero _ _ (hp.2 i)
    have hl₀ : l₀≠0 := fun h ↦ hp.1 (e.symm (0,0)) (congrFun h (0,0))
    have hr₀ : r₀≠0 := fun h ↦ hp.2 (e.symm (0,0)) (congrFun h (0,0))
    have hl' : l ∘ e.symm=normalizedGaussianDirection l₀ :=
      (normalizedGaussianDirection_comp_equiv p.1 e.symm).symm
    have hr' : r ∘ e.symm=normalizedGaussianDirection r₀ :=
      (normalizedGaussianDirection_comp_equiv p.2 e.symm).symm
    have hU : blockMass (l ∘ e.symm)=u (coords p) := by
      change blockMass (l ∘ e.symm)=pathPhaseNormalizedMassProfile (blockMass l₀)
      rw [hl',blockMass_normalizedGaussianDirection]
    have hT : blockMass (r ∘ e.symm)=t (coords p) := by
      change blockMass (r ∘ e.symm)=pathPhaseNormalizedMassProfile (blockMass r₀)
      rw [hr',blockMass_normalizedGaussianDirection]
    have hA : pathPhaseBlockAngles (fun i ↦ conj ((l ∘ e.symm) i)) (r ∘ e.symm)=(coords p).2 := by
      rw [hl',hr']
      exact pathPhaseBlockAngles_normalized_reference l₀ r₀ hl₀ hr₀
    have hw' : ∀ j,‖pathPhaseBlockAngles (fun i ↦ conj ((l ∘ e.symm) i)) (r ∘ e.symm) j‖<1 := by
      rw [hA]
      exact hw
    have h := (openJointMarkedFibre_eq_profileAngle hW z l r hl hr ho hw').1
    change jointSpectralFibreWeight (W+2) S hS z l r*jointProjectiveLineMark (W+2) S l r =
      pathPhaseProfileFibreFactor W (blockMass (fun i ↦ conj (l (e.symm i)))) (blockMass (r ∘ e.symm))*
        pathPhaseAngleFibre W (blockMass (fun i ↦ conj (l (e.symm i)))) (blockMass (r ∘ e.symm)) z
          (pathPhaseBlockAngles (fun i ↦ conj (l (e.symm i))) (r ∘ e.symm)) at h
    rw [show (fun i ↦ conj (l (e.symm i)))=fun i ↦ conj ((l ∘ e.symm) i) from rfl,
      blockMass_conj,hU,hT,hA] at h
    unfold openJointMassAngle
    change _*(_*F ((blockMass (l ∘ e.symm),blockMass (r ∘ e.symm)),
      pathPhaseBlockAngles (fun i ↦ conj (l (e.symm i))) (r ∘ e.symm)))=_
    change _*(_*F ((blockMass (l ∘ e.symm),blockMass (r ∘ e.symm)),
      pathPhaseBlockAngles (fun i ↦ conj ((l ∘ e.symm) i)) (r ∘ e.symm)))=_
    rw [hU,hT,hA,← mul_assoc,h]
    exact mul_assoc ..
  rw [lintegral_congr_ae hPoint,hcoord.lintegral_comp hG]
  exact lintegral_prod _ hG.aemeasurable

end NHBandPoisson
