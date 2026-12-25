module

public import NHBandPoisson.OpenMarkedReferenceSpectralLaw

/-! The marked open-path fiber disintegrates against the conditional angle
law in Lemma 8.2. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NHBandPoisson

variable {n : ℕ}

noncomputable def openMarkedMassAngleMap (W n : ℕ)
    (p : JointLinePair (OpenJointScalarCount (W+2) (n+1))) : PathMassPair n × (Fin (n+1) → ℂ) :=
  openJointMassAngle (by omega : 0<W+2) (normalizedGaussianDirection p.1) (normalizedGaussianDirection p.2)

private theorem measurable_openMarkedMassAngleMap (W n : ℕ) :
    Measurable (openMarkedMassAngleMap W n) := by
  let f (p : JointLinePair (OpenJointScalarCount (W+2) (n+1))) :=
    (normalizedGaussianDirection p.1,normalizedGaussianDirection p.2)
  have hf : Measurable f := (measurable_normalizedGaussianDirection.comp measurable_fst).prodMk
    (measurable_normalizedGaussianDirection.comp measurable_snd)
  let G (p : JointLinePair (OpenJointScalarCount (W+2) (n+1))) :=
    openJointMassAngle (by omega : 0<W+2) p.1 p.2
  have hG : Measurable G := measurable_openJointMassAngle (n:=n) (by omega : 0<W+2)
  change Measurable (G ∘ f)
  exact hG.comp hf

/-- The mass profiles and angles under the marked spectral fiber. -/
noncomputable def openMarkedMassAngleLaw (W n : ℕ) (z : ℂ) :
    Measure (PathMassPair n × (Fin (n+1) → ℂ)) :=
  (openMarkedReferenceLaw W n z).map (openMarkedMassAngleMap W n)

/-- Marginal intensity of the two unit eigenvectors' mass profiles. -/
noncomputable def openMarkedMassPairLaw (W n : ℕ) (z : ℂ) : Measure (PathMassPair n) :=
  (openMarkedMassAngleLaw W n z).map Prod.fst

private noncomputable def pathMassPairNormalize (q : PathMassPair n) : PathMassPair n :=
  (pathPhaseNormalizedMassProfile q.1,pathPhaseNormalizedMassProfile q.2)

private theorem measurable_pathMassPairNormalize : Measurable (pathMassPairNormalize (n:=n)) :=
  (measurable_pathPhaseNormalizedMassProfile.comp measurable_fst).prodMk
    (measurable_pathPhaseNormalizedMassProfile.comp measurable_snd)

private noncomputable def pathRawMassPairMeasure (W n : ℕ) : Measure (PathMassPair n) :=
  (pathPhaseRawMassLaw W n).prod (pathPhaseRawMassLaw W n)

private instance (W n : ℕ) : IsProbabilityMeasure (pathRawMassPairMeasure W n) := by
  unfold pathRawMassPairMeasure
  infer_instance

private noncomputable def pathAnglePartition (W : ℕ) (z : ℂ) (p : PathMassPair n) : ℝ≥0∞ :=
  ∫⁻ w,pathPhaseAngleFibre W p.1 p.2 z w ∂pathPhaseAnglePi W n

private theorem measurable_pathAnglePartition (W : ℕ) (z : ℂ) :
    Measurable (pathAnglePartition (n:=n) W z) := by
  let G (p : PathMassPair n × (Fin (n+1) → ℂ)) := pathPhaseAngleFibre W p.1.1 p.1.2 z p.2
  have hG : Measurable G := measurable_pathPhaseAngleFibre_comp W
    measurable_fst.fst measurable_fst.snd measurable_const measurable_snd
  exact hG.lintegral_prod_right'

private noncomputable def pathMarkedRawMassPairDensity (W : ℕ) (z : ℂ) (q : PathMassPair n) : ℝ≥0∞ :=
  let p := pathMassPairNormalize q
  pathPhaseProfileFibreFactor W p.1 p.2*pathAnglePartition W z p

private theorem measurable_pathMarkedRawMassPairDensity (W : ℕ) (z : ℂ) :
    Measurable (pathMarkedRawMassPairDensity (n:=n) W z) :=
  ((measurable_pathPhaseProfileFibreFactor_comp W measurable_fst measurable_snd).mul
    (measurable_pathAnglePartition W z)).comp measurable_pathMassPairNormalize

private theorem lintegral_openMarkedMassAngleLaw (W n : ℕ) (z : ℂ)
    {F : PathMassPair n × (Fin (n+1) → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p,F p ∂openMarkedMassAngleLaw W n z)=
      ∫⁻ q,∫⁻ w,let p := pathMassPairNormalize q
        pathPhaseProfileFibreFactor W p.1 p.2*(pathPhaseAngleFibre W p.1 p.2 z w*F (p,w))
        ∂pathPhaseAnglePi W n ∂pathRawMassPairMeasure W n := by
  unfold openMarkedMassAngleLaw
  rw [lintegral_map hF (measurable_openMarkedMassAngleMap W n)]
  have h := lintegral_openMarkedReferenceLaw W n z (hF.comp (measurable_openMarkedMassAngleMap W n))
  have hEq := lintegral_openJointMarkedReference_massAngle W n z hF
  simp only [Function.comp_apply] at h
  rw [h]
  simpa only [openMarkedReferenceWeight,openMarkedMassAngleMap,pathMassPairNormalize,
    pathRawMassPairMeasure,mul_assoc] using hEq

private theorem lintegral_openMarkedMassPairLaw (W n : ℕ) (z : ℂ)
    {F : PathMassPair n → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p,F p ∂openMarkedMassPairLaw W n z)=
      ∫⁻ q,pathMarkedRawMassPairDensity W z q*F (pathMassPairNormalize q) ∂pathRawMassPairMeasure W n := by
  unfold openMarkedMassPairLaw
  have hF' : Measurable (fun p : PathMassPair n × (Fin (n+1) → ℂ) ↦ F p.1) := hF.comp measurable_fst
  rw [lintegral_map hF measurable_fst,lintegral_openMarkedMassAngleLaw W n z hF']
  apply lintegral_congr
  intro q
  let p := pathMassPairNormalize q
  let C := pathPhaseProfileFibreFactor W p.1 p.2
  let D := pathPhaseAngleFibre W p.1 p.2 z
  have hD : Measurable D :=
    measurable_pathPhaseAngleFibre_comp W measurable_const measurable_const measurable_const measurable_id
  change (∫⁻ w,C*(D w*F p) ∂pathPhaseAnglePi W n)=_
  have hDF : Measurable (fun w ↦ D w*F p) := hD.mul_const _
  rw [lintegral_const_mul _ hDF,lintegral_mul_const _ hD]
  exact (mul_assoc ..).symm

private theorem openMarkedMassPairLaw_eq_map (W n : ℕ) (z : ℂ) :
    openMarkedMassPairLaw W n z=((pathRawMassPairMeasure W n).withDensity
      (pathMarkedRawMassPairDensity W z)).map pathMassPairNormalize := by
  ext S hS
  rw [← lintegral_indicator_one hS,← lintegral_indicator_one hS]
  let F : PathMassPair n → ℝ≥0∞ := S.indicator 1
  have hF : Measurable F := measurable_const.indicator hS
  change (∫⁻ p,F p ∂openMarkedMassPairLaw W n z)=_
  rw [lintegral_openMarkedMassPairLaw W n z hF,lintegral_map hF measurable_pathMassPairNormalize]
  exact (lintegral_withDensity_eq_lintegral_mul _ (measurable_pathMarkedRawMassPairDensity W z)
    (hF.comp measurable_pathMassPairNormalize)).symm

private theorem lintegral_pathMarkedRawMassPairDensity_ne_top (W n : ℕ) (z : ℂ)
    (hz : openMarkedReferenceLaw W n z Set.univ≠⊤) :
    (∫⁻ q,pathMarkedRawMassPairDensity W z q ∂pathRawMassPairMeasure W n)≠⊤ := by
  have he := lintegral_openMarkedMassPairLaw W n z (measurable_const (a:=(1:ℝ≥0∞)))
  simp only [mul_one,lintegral_const,one_mul] at he
  rw [← he,openMarkedMassPairLaw,Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ,
    openMarkedMassAngleLaw,Measure.map_apply (measurable_openMarkedMassAngleMap W n) MeasurableSet.univ,
    Set.preimage_univ]
  exact hz

set_option maxHeartbeats 1600000 in
/-- The normalized angle slice is the conditional law given both profiles
for almost every spectral parameter of the marked intensity. -/
theorem lintegral_openMarkedMassAngleLaw_conditional (W n : ℕ) (z : ℂ)
    (hz : openMarkedReferenceLaw W n z Set.univ≠⊤)
    {F : PathMassPair n × (Fin (n+1) → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p,F p ∂openMarkedMassAngleLaw W n z)=
      ∫⁻ q,∫⁻ w,F (q,w) ∂pathFixedMassAngleLaw W q.1 q.2 z ∂openMarkedMassPairLaw W n z := by
  rw [lintegral_openMarkedMassAngleLaw W n z hF,lintegral_openMarkedMassPairLaw W n z
    (measurable_lintegral_pathFixedMassAngleLaw W z hF)]
  apply lintegral_congr_ae
  filter_upwards [ae_lt_top (measurable_pathMarkedRawMassPairDensity W z)
    (lintegral_pathMarkedRawMassPairDensity_ne_top W n z hz)] with q hq
  let p := pathMassPairNormalize q
  let C := pathPhaseProfileFibreFactor W p.1 p.2
  let D := pathPhaseAngleFibre W p.1 p.2 z
  let H (w : Fin (n+1) → ℂ) := F (p,w)
  have hD : Measurable D :=
    measurable_pathPhaseAngleFibre_comp W measurable_const measurable_const measurable_const measurable_id
  have hH : Measurable H := hF.comp (measurable_const.prodMk measurable_id)
  have hDH : Measurable (fun w ↦ D w*H w) := hD.mul hH
  change (∫⁻ w,C*(D w*H w) ∂pathPhaseAnglePi W n)=
    (C*pathAnglePartition W z p)*(∫⁻ w,H w ∂pathFixedMassAngleLaw W p.1 p.2 z)
  rw [lintegral_const_mul _ hDH]
  by_cases hC : C=0
  · simp [hC]
  · have hP : pathAnglePartition W z p≠⊤ := by
      intro h
      change C*pathAnglePartition W z p<⊤ at hq
      rw [h,ENNReal.mul_top hC] at hq
      exact (lt_irrefl _) hq
    rw [lintegral_pathPhaseAngleFibre_eq_angularLaw W z p hP hH]
    exact (mul_assoc ..).symm

private theorem ae_openMarkedMassPairLaw_finiteAngles (W n : ℕ) (z : ℂ)
    (hz : openMarkedReferenceLaw W n z Set.univ≠⊤) :
    ∀ᵐ p ∂openMarkedMassPairLaw W n z,pathAnglePartition W z p≠⊤ := by
  rw [openMarkedMassPairLaw_eq_map]
  have hS : MeasurableSet {p : PathMassPair n | pathAnglePartition W z p≠⊤} :=
    (measurableSet_eq_fun (measurable_pathAnglePartition W z) measurable_const).compl
  apply (ae_map_iff measurable_pathMassPairNormalize.aemeasurable hS).mpr
  rw [ae_withDensity_iff (measurable_pathMarkedRawMassPairDensity W z)]
  filter_upwards [ae_lt_top (measurable_pathMarkedRawMassPairDensity W z)
    (lintegral_pathMarkedRawMassPairDensity_ne_top W n z hz)] with q hq h₀
  let p := pathMassPairNormalize q
  let C := pathPhaseProfileFibreFactor W p.1 p.2
  change C*pathAnglePartition W z p<⊤ at hq
  change C*pathAnglePartition W z p≠0 at h₀
  change pathAnglePartition W z p≠⊤
  intro hp
  have hC : C≠0 := fun h ↦ h₀ (by rw [h,zero_mul])
  rw [hp,ENNReal.mul_top hC] at hq
  exact (lt_irrefl _) hq

private theorem ae_openMarkedMassPairLaw_left_pos (W n : ℕ) (z : ℂ) :
    ∀ᵐ q ∂openMarkedMassPairLaw W n z,∀ j,0<q.1 j := by
  let k := OpenJointScalarCount (W+2) (n+1)
  let μ := (jointReferenceGaussian k).prod (jointReferenceGaussian k)
  let hW : 0<W+2 := by omega
  let e := openJointScalarSiteEquiv (W+2) (n+1) hW (Nat.succ_pos n)
  let M := openMarkedMassAngleMap W n
  let P (p : JointLinePair k) := (M p).1
  have hM : Measurable M := measurable_openMarkedMassAngleMap W n
  have hP : Measurable P := measurable_fst.comp hM
  have hSet : MeasurableSet {q : PathMassPair n | ∀ j,0<q.1 j} := by
    have he : {q : PathMassPair n | ∀ j,0<q.1 j}=⋂ j : Fin (n+1),{q | 0<q.1 j} := by
      ext q
      simp only [Set.mem_setOf_eq,Set.mem_iInter]
    rw [he]
    exact MeasurableSet.iInter (fun j ↦
      measurableSet_lt measurable_const ((measurable_pi_apply j).comp measurable_fst))
  unfold openMarkedMassPairLaw openMarkedMassAngleLaw
  rw [Measure.map_map measurable_fst hM]
  change ∀ᵐ q ∂(openMarkedReferenceLaw W n z).map P,∀ j,0<q.1 j
  apply (ae_map_iff hP.aemeasurable hSet).mpr
  change ∀ᵐ p ∂μ.withDensity (fun p ↦ openMarkedReferenceWeight W n (z,p)),∀ j,0<(P p).1 j
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_jointReferenceGaussianPair_coords_ne_zero (n:=k)] with p hp
  change ∀ j,0<blockMass (normalizedGaussianDirection p.1 ∘ e.symm) j
  exact blockMass_pos_of_coords_ne_zero hW _ (fun i ↦
    normalizedGaussianDirection_apply_ne_zero _ _ (hp.1 (e.symm i)))

/-- Lemma 8.2 for the marked open-path law. Conditional on the two mass
profiles, the same-block normalized overlap has a uniformly bounded
second moment on regular right profiles. The statement applies at almost
every spectral point and almost every pair of masses in its fiber. -/
theorem lemma8_2 {c : ℝ} (hc : 0<c) (hc' : c≤1) :
    ∃ K : ℝ≥0∞, K≠⊤ ∧ ∀ (W n : ℕ), 4/c≤(W+2:ℝ) →
      ∀ᵐ z : ℂ ∂volume, ‖z‖≤1 →
      ∀ᵐ q ∂openMarkedMassPairLaw W n z, pathPhaseProfileRegular c z q.2 →
        IsProbabilityMeasure (pathFixedMassAngleLaw W q.1 q.2 z) ∧
        (∫⁻ w,ENNReal.ofReal ((pathSameBlockOverlap W q.1 q.2 w)^2)
          ∂pathFixedMassAngleLaw W q.1 q.2 z)≤K := by
  obtain ⟨K,hK,hBound⟩ := lemma8_2_fixedMassAngleLaw hc hc'
  refine ⟨K,hK,?_⟩
  intro W n hW
  filter_upwards [ae_openMarkedReferenceLaw_univ_ne_top W n] with z hz hBulk
  filter_upwards [ae_openMarkedMassPairLaw_finiteAngles W n z hz,
    ae_openMarkedMassPairLaw_left_pos W n z] with q hFinite hPos hReg
  exact ⟨isProbabilityMeasure_pathFixedMassAngleLaw W q.1 q.2 z hFinite,
    hBound n W hW q.1 q.2 hPos z hBulk hReg hFinite⟩

end NHBandPoisson
