module

public import NHBandPoisson.JointPhaseProfileFibreFactor
public import NHBandPoisson.OpenRegularProfileParameters

/-! The two inverse powers of the mark are comparable after averaging
the open-path joint spectral weight over ordinary Gaussian lines. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators ComplexConjugate ENNReal NNReal

namespace NHBandPoisson

variable {W n : ℕ}

noncomputable def openJointRightProfile (hW : 0<W+2)
    (r : Fin (OpenJointScalarCount (W+2) (n+1)+1) → ℂ) : Fin (n+1) → ℝ :=
  blockMass (r ∘ (openJointScalarSiteEquiv (W+2) (n+1) hW (Nat.succ_pos n)).symm)

theorem measurable_openJointRightProfile (hW : 0<W+2) : Measurable (openJointRightProfile (n:=n) hW) := by
  let e := openJointScalarSiteEquiv (W+2) (n+1) hW (Nat.succ_pos n)
  let R (r : Fin (OpenJointScalarCount (W+2) (n+1)+1) → ℂ) := r ∘ e.symm
  have hR : Measurable R := measurable_pi_iff.mpr (fun i ↦ measurable_pi_apply (e.symm i))
  apply measurable_pi_iff.mpr
  intro j
  exact (continuous_blockMass j).measurable.comp hR

noncomputable def pathPhaseRegularProfileIndicator (c : ℝ) (z : ℂ) (t : Fin (n+1) → ℝ) : ℝ≥0∞ :=
  {p : ℂ × (Fin (n+1) → ℝ) | pathPhaseProfileRegular c p.1 p.2}.indicator 1 (z,t)

theorem measurable_pathPhaseRegularProfileIndicator (c : ℝ) :
    Measurable (fun p : ℂ × (Fin (n+1) → ℝ) ↦ pathPhaseRegularProfileIndicator c p.1 p.2) :=
  measurable_const.indicator (measurableSet_pathPhaseProfileRegular c)

noncomputable def openJointGaussianSiteReindex (hW : 0<W+2)
    (v : Fin (OpenJointScalarCount (W+2) (n+1)+1) → ℂ) : BandVector (W+2) (n+1) :=
  v ∘ (openJointScalarSiteEquiv (W+2) (n+1) hW (Nat.succ_pos n)).symm

theorem measurePreserving_openJointGaussianSiteReindex (hW : 0<W+2) :
    MeasurePreserving (openJointGaussianSiteReindex (n:=n) hW)
      (jointReferenceGaussian (OpenJointScalarCount (W+2) (n+1))) (pathPhaseSiteReferenceGaussian W n) := by
  let e := openJointScalarSiteEquiv (W+2) (n+1) hW (Nat.succ_pos n)
  have h := measurePreserving_piCongrLeft (fun _ : Site (W+2) (n+1) ↦ circularGaussian (1/2)) e
  have he : (MeasurableEquiv.piCongrLeft (fun _ : Site (W+2) (n+1) ↦ ℂ) e :
      (Fin (OpenJointScalarCount (W+2) (n+1)+1) → ℂ) → BandVector (W+2) (n+1)) =
      openJointGaussianSiteReindex hW := by
    funext v i
    change (MeasurableEquiv.piCongrLeft (fun _ : Site (W+2) (n+1) ↦ ℂ) e) v i=v (e.symm i)
    simpa only [Equiv.symm_symm] using (piCongrLeft_complex_apply e.symm v i)
  exact he ▸ h

theorem pathPhaseBlockReference_raw_norm_lt_one (W n : ℕ) :
    ∀ᵐ p ∂(pathPhaseSiteReferenceGaussian W n).prod (pathPhaseSiteReferenceGaussian W n),
      ∀ j,‖pathPhaseRawReferenceAngles p.1 p.2 j‖<1 := by
  let μ := pathPhaseSiteReferenceGaussian W n
  let ν := (pathPhaseRawMassLaw W n).prod (pathPhaseRawMassLaw W n)
  let α := pathPhaseAnglePi W n
  let w (p : BandVector (W+2) (n+1) × BandVector (W+2) (n+1)) := pathPhaseRawReferenceAngles p.1 p.2
  have h : MeasurePreserving w (μ.prod μ) α :=
    (measurePreserving_snd (μ:=ν) (ν:=α)).comp (measurePreserving_pathPhaseRawReference_masses_angles W n)
  have h' : ∀ᵐ x ∂(μ.prod μ).map w,∀ j,‖x j‖<1 := by
    rw [h.map_eq]
    exact ae_pathPhaseAnglePi_norm_lt_one W n
  exact ae_of_ae_map h.measurable.aemeasurable h'

set_option maxHeartbeats 4600000 in
theorem exists_openJointRegularReference_inverseMark_le {c : ℝ} (hc : 0<c) (hc' : c≤1) :
    ∃ K : ℝ≥0∞, K≠⊤ ∧ ∀ n W : ℕ, 4/c≤(W+2:ℝ) →
    ∀ z : ℂ, ‖z‖≤1 →
    let hW : 0<W+2 := by omega
    let n₀ := OpenJointScalarCount (W+2) (n+1)
    let S := openJointScalarSupport hW (Nat.succ_pos n)
    let hS := openJointScalarSupport_pivots hW (Nat.succ_pos n)
    let μ := (jointReferenceGaussian n₀).prod (jointReferenceGaussian n₀)
    let L (p : JointLinePair n₀) := normalizedGaussianDirection p.1
    let R (p : JointLinePair n₀) := normalizedGaussianDirection p.2
    let J (p : JointLinePair n₀) := jointSpectralFibreWeight (W+2) S hS z (L p) (R p)
    let Γ (p : JointLinePair n₀) := jointProjectiveLineMark (W+2) S (L p) (R p)
    let I (p : JointLinePair n₀) := pathPhaseRegularProfileIndicator c z (openJointRightProfile hW (R p))
    (∫⁻ p,J p*(Γ p)⁻¹*I p ∂μ)≤K*(∫⁻ p,J p*Γ p*I p ∂μ) := by
  obtain ⟨K,hK,hBound⟩ := exists_lintegral_pathPhaseAngleFibre_inverseMark_sq_le hc hc' (by norm_num : 0≤(20:ℝ))
  refine ⟨K,hK,?_⟩
  intro n W hWidth z hz hW n₀ S hS μ L R J Γ I
  let X := Fin (n+1) → ℝ
  let A := Fin (n+1) → ℂ
  let μ₁ := pathPhaseRawMassLaw W n
  let α := pathPhaseAnglePi W n
  let ν := (μ₁.prod μ₁).prod α
  let useProfile (p : X × X) :=
    (∀ j,0<pathPhaseNormalizedMassProfile p.1 j) ∧
      pathPhaseProfileRegular c z (pathPhaseNormalizedMassProfile p.2)
  let u (p : X × X) := pathPhaseNormalizedMassProfile p.1
  let t (p : X × X) := pathPhaseNormalizedMassProfile p.2
  let P (p : X × X) := {q | useProfile q}.indicator (fun q ↦ pathPhaseProfileFibreFactor W (u q) (t q)) p
  have hu : Measurable u := measurable_pathPhaseNormalizedMassProfile.comp measurable_fst
  have ht : Measurable t := measurable_pathPhaseNormalizedMassProfile.comp measurable_snd
  have hpos : MeasurableSet {q : X × X | ∀ j,0<u q j} := by
    have h : {q : X × X | ∀ j,0<u q j}=⋂ j : Fin (n+1),{q | 0<u q j} := by ext q; simp
    rw [h]
    exact MeasurableSet.iInter (fun j ↦ measurableSet_lt measurable_const ((measurable_pi_apply j).comp hu))
  have hreg : MeasurableSet {q : X × X | pathPhaseProfileRegular c z (t q)} :=
    (measurable_const.prodMk ht) (measurableSet_pathPhaseProfileRegular c)
  have hP : Measurable P := (measurable_pathPhaseProfileFibreFactor_comp W hu ht).indicator (hpos.inter hreg)
  let F (q : (X × X) × A) := pathPhaseAngleFibre W (u q.1) (t q.1) z q.2
  let G (q : (X × X) × A) := ENNReal.ofReal ((pathPhaseAngleInverseMark W (u q.1) (t q.1) q.2)^2)
  have hF : Measurable F := measurable_pathPhaseAngleFibre_comp W (hu.comp measurable_fst)
    (ht.comp measurable_fst) measurable_const measurable_snd
  have hG : Measurable G := ENNReal.measurable_ofReal.comp ((measurable_pathPhaseAngleInverseMark_comp W
    (hu.comp measurable_fst) (ht.comp measurable_fst) measurable_snd).pow_const 2)
  let D (q : (X × X) × A) := P q.1*F q
  let E (q : (X × X) × A) := P q.1*(F q*G q)
  have hD : Measurable D := (hP.comp measurable_fst).mul hF
  have hE : Measurable E := (hP.comp measurable_fst).mul (hF.mul hG)
  have hSlice (p : X × X) :
      (∫⁻ w,E (p,w) ∂α)≤K*(∫⁻ w,D (p,w) ∂α) := by
    by_cases h : useProfile p
    · have hF' : Measurable (fun w ↦ F (p,w)) := hF.comp (measurable_const.prodMk measurable_id)
      have hG' : Measurable (fun w ↦ G (p,w)) := hG.comp (measurable_const.prodMk measurable_id)
      change (∫⁻ w,P p*(F (p,w)*G (p,w)) ∂α)≤K*(∫⁻ w,P p*F (p,w) ∂α)
      have hFG : Measurable (fun w ↦ F (p,w)*G (p,w)) := hF'.mul hG'
      rw [lintegral_const_mul _ hFG,lintegral_const_mul _ hF',mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hBound n W hWidth (u p) (t p) h.1 h.2.1 z hz
        (pathPhaseProfileRegular_neighborRatios h.2) (pathPhaseProfileRegular_margins h.2)) zero_le
    · have hP₀ : P p=0 := Set.indicator_of_notMem (show p∉{q | useProfile q} from h) _
      change (∫⁻ w,P p*(F (p,w)*G (p,w)) ∂α)≤_
      simp [hP₀]
  have hLaw : (∫⁻ q,E q ∂ν)≤K*(∫⁻ q,D q ∂ν) := by
    unfold ν
    rw [lintegral_prod _ hE.aemeasurable,lintegral_prod _ hD.aemeasurable,
      ← lintegral_const_mul _ hD.lintegral_prod_right']
    exact lintegral_mono hSlice
  let reindex := openJointGaussianSiteReindex (n:=n) hW
  let site (p : JointLinePair n₀) := (reindex p.1,reindex p.2)
  let mapProfile (p : BandVector (W+2) (n+1) × BandVector (W+2) (n+1)) :=
    ((blockMass p.1,blockMass p.2),pathPhaseRawReferenceAngles p.1 p.2)
  let coords (p : JointLinePair n₀) := mapProfile (site p)
  let μs := pathPhaseSiteReferenceGaussian W n
  have hsite : MeasurePreserving site μ (μs.prod μs) :=
    (measurePreserving_openJointGaussianSiteReindex (n:=n) hW).prod
      (measurePreserving_openJointGaussianSiteReindex (n:=n) hW)
  have hcoord : MeasurePreserving coords μ ν := (measurePreserving_pathPhaseRawReference_masses_angles W n).comp hsite
  have hwA : ∀ᵐ p ∂μ, ∀ j,‖pathPhaseRawReferenceAngles (site p).1 (site p).2 j‖<1 := by
    have h : ∀ᵐ q ∂μ.map site,∀ j,‖pathPhaseRawReferenceAngles q.1 q.2 j‖<1 := by
      rw [hsite.map_eq]
      exact pathPhaseBlockReference_raw_norm_lt_one W n
    exact ae_of_ae_map hsite.measurable.aemeasurable h
  have hPoint : ∀ᵐ p ∂μ, J p*Γ p*I p=D (coords p) ∧ J p*(Γ p)⁻¹*I p=E (coords p) := by
    filter_upwards [ae_jointReferenceGaussianPair_coords_ne_zero (n:=n₀),
      ae_jointReferenceGaussianPair_overlap_ne_zero (n:=n₀),hwA] with p hp ho hw
    let e := openJointScalarSiteEquiv (W+2) (n+1) hW (Nat.succ_pos n)
    let l := L p
    let r := R p
    let l₀ := (site p).1
    let r₀ := (site p).2
    let q := (coords p).1
    have hl (i : Fin (n₀+1)) : l i≠0 := normalizedGaussianDirection_apply_ne_zero _ _ (hp.1 i)
    have hr (i : Fin (n₀+1)) : r i≠0 := normalizedGaussianDirection_apply_ne_zero _ _ (hp.2 i)
    have hL₀ : l₀≠0 := fun h ↦ hp.1 (e.symm (0,0)) (congrFun h (0,0))
    have hR₀ : r₀≠0 := fun h ↦ hp.2 (e.symm (0,0)) (congrFun h (0,0))
    have hl' : l ∘ e.symm=normalizedGaussianDirection l₀ :=
      (normalizedGaussianDirection_comp_equiv p.1 e.symm).symm
    have hr' : r ∘ e.symm=normalizedGaussianDirection r₀ :=
      (normalizedGaussianDirection_comp_equiv p.2 e.symm).symm
    have hU : blockMass (fun i ↦ conj (l (e.symm i)))=u q := by
      change blockMass (fun i ↦ conj ((l ∘ e.symm) i))=_
      rw [blockMass_conj,hl',blockMass_normalizedGaussianDirection]
    have hT : blockMass (r ∘ e.symm)=t q := by
      rw [hr',blockMass_normalizedGaussianDirection]
    have hW' : pathPhaseBlockAngles (fun i ↦ conj (l (e.symm i))) (r ∘ e.symm)=(coords p).2 := by
      change pathPhaseBlockAngles (fun i ↦ conj ((l ∘ e.symm) i)) (r ∘ e.symm)=_
      rw [hl',hr']
      exact pathPhaseBlockAngles_normalized_reference l₀ r₀ hL₀ hR₀
    have h := openJointMarkedFibre_eq_profileAngle hW z l r hl hr ho (by rwa [hW'])
    rw [hU,hT,hW'] at h
    have hUp (j : Fin (n+1)) : 0<u q j := by
      rw [← hU]
      have h₀ : conj (l (e.symm (j,0)))≠0 := by simpa using hl (e.symm (j,0))
      exact (sq_pos_of_pos (norm_pos_iff.mpr h₀)).trans_le (Finset.single_le_sum
        (f:=fun k : Fin (W+2) ↦ ‖conj (l (e.symm (j,k)))‖^2) (fun _ _ ↦ by positivity)
        (Finset.mem_univ 0))
    have hI : I p=pathPhaseRegularProfileIndicator c z (t q) := by
      change pathPhaseRegularProfileIndicator c z (blockMass (r ∘ e.symm))=_
      rw [hT]
    by_cases hReg : pathPhaseProfileRegular c z (t q)
    · have hI₁ : I p=1 := by
        rw [hI,pathPhaseRegularProfileIndicator,Set.indicator_of_mem (show (z,t q)∈_ from hReg)]
        rfl
      have hpr : q∈{q | useProfile q} := ⟨hUp,hReg⟩
      have hP₁ : P q=pathPhaseProfileFibreFactor W (u q) (t q) := Set.indicator_of_mem hpr _
      rw [hI₁,mul_one,mul_one]
      change J p*Γ p=P q*F (coords p) ∧ J p*(Γ p)⁻¹=P q*(F (coords p)*G (coords p))
      rw [hP₁]
      exact h
    · have hI₀ : I p=0 := by
        rw [hI,pathPhaseRegularProfileIndicator,
          Set.indicator_of_notMem (show (z,t q)∉_ from hReg)]
      have hpr : q∉{q | useProfile q} := fun h ↦ hReg h.2
      have hP₀ : P q=0 := Set.indicator_of_notMem hpr _
      change J p*Γ p*I p=P q*F (coords p) ∧ J p*(Γ p)⁻¹*I p=P q*(F (coords p)*G (coords p))
      rw [hI₀,hP₀,mul_zero,mul_zero,zero_mul,zero_mul]
      exact ⟨rfl,rfl⟩
  have h₁ : (∫⁻ p,J p*Γ p*I p ∂μ)=∫⁻ q,D q ∂ν :=
    (lintegral_congr_ae (hPoint.mono fun _ h ↦ h.1)).trans (hcoord.lintegral_comp hD)
  have h₂ : (∫⁻ p,J p*(Γ p)⁻¹*I p ∂μ)=∫⁻ q,E q ∂ν :=
    (lintegral_congr_ae (hPoint.mono fun _ h ↦ h.2)).trans (hcoord.lintegral_comp hE)
  rw [h₁,h₂]
  exact hLaw

end NHBandPoisson
