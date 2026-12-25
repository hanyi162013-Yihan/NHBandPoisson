module

public import NHBandPoisson.CrossoverCanonicalMicroscopicCoordinates
public import NHBandPoisson.CrossoverCanonicalSchurEnergyTail
public import NHBandPoisson.CrossoverSpatialMicroscopicStrictTail
public import NHBandPoisson.CrossoverSourceUnclippingMoments

/-! The absolute strict energy tail has the same microscopic Jacobian
as the signed canonical Schur integral. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "X" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "P" => FlagLowerEntry (k+1)
local notation "T" => P→ℂ

def crossoverMicroscopicStrictSchurMeasure (k : ℕ) :
    Measure (FlagLowerEntry (k+1)→ℂ) :=
  (ENNReal.ofReal Real.pi⁻¹)^Fintype.card (FlagLowerEntry (k+1)) • volume

instance crossoverMicroscopicStrictSchurMeasure.instSFinite (k : ℕ) :
    SFinite (crossoverMicroscopicStrictSchurMeasure k) := by
  unfold crossoverMicroscopicStrictSchurMeasure
  infer_instance

set_option maxHeartbeats 7200000 in
theorem ginibreCanonicalSchurEnergyTail_eq_microscopic
    (a : ℂ) (d : F→ℂ) {W : ℝ} (hW : 0<W) (r : ℝ) (x : X) (S : J→M) (Y : J→G) :
    let σ := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    let z (i : F) := a+(σ:ℂ)*d i
    let C : Set T := {t | r≤W*ginibreRingPhysicalSchurCost x ((σ:ℂ) • schurFlagUpperOfSpectral d t)}
    ginibreCanonicalSchurEnergyTail a z W r x S Y=
      ∫⁻ t in C,ENNReal.ofReal ‖ginibreCanonicalShiftedSchurIntegrand a z W x S Y ((σ:ℂ) • t)‖
        ∂crossoverMicroscopicStrictSchurMeasure k := by
  intro σ z C
  let N := (l+1:ℝ)*W
  have hN : 0<N := mul_pos (by positivity) hW
  have hσ : 0<σ := inv_pos.mpr (Real.sqrt_pos.mpr hN)
  let d' (i : F) := z i-a
  let E : Set T := {t | r≤W*ginibreRingPhysicalSchurCost x (schurFlagUpperOfSpectral d' t)}
  let F₀ (t : T) := ENNReal.ofReal ‖ginibreCanonicalShiftedSchurIntegrand a z W x S Y t‖
  let g (t : T) := σ • t
  have hg : Measurable g := measurable_const_smul σ
  have hG (t : T) : g t=(σ:ℂ) • t := by
    funext i
    rfl
  let source (t : T) : M := schurFlagUpperOfSpectral d' t
  let ins (t : T) : X×M := (x,source t)
  have hs : Measurable source :=
    continuous_schurFlagUpperOfSpectral.measurable.comp (measurable_const.prodMk measurable_id)
  have hi : Measurable ins := measurable_const.prodMk hs
  let cost (p : X×M) := ginibreRingPhysicalSchurCost p.1 p.2
  have hc : Measurable cost := measurable_ginibreRingPhysicalSchurCost
  have hE : MeasurableSet E := measurableSet_le measurable_const
    ((hc.comp hi).const_mul W)
  let read (t : T) : (X×(J→M)×(J→G))×T := ((x,S,Y),t)
  have hr : Measurable read := measurable_const.prodMk measurable_id
  let mark (p : (X×(J→M)×(J→G))×T) :=
    ginibreCanonicalShiftedSchurIntegrand a z W p.1.1 p.1.2.1 p.1.2.2 p.2
  have hm : Measurable mark := measurable_ginibreCanonicalShiftedSchurIntegrand a z W
  have hF₀ : Measurable F₀ := (hm.comp hr).norm.ennreal_ofReal
  have hPre : g ⁻¹' E=C := by
    have hEq : d'=fun i ↦ (σ:ℂ)*d i := funext fun i ↦ add_sub_cancel_left _ _
    ext t
    change (r≤W*ginibreRingPhysicalSchurCost x (schurFlagUpperOfSpectral d' (g t))) ↔
      r≤W*ginibreRingPhysicalSchurCost x ((σ:ℂ) • schurFlagUpperOfSpectral d t)
    rw [hG,hEq,schurFlagUpperOfSpectral_scale]
  have hDim : Module.finrank ℝ T=2*Fintype.card P := by
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex,Nat.mul_comm]
  have hJac : ((σ^(2*Fintype.card P))⁻¹:ℝ)=N^Fintype.card P := by
    change ((((Real.sqrt N)⁻¹)^(2*Fintype.card P))⁻¹:ℝ)=_
    rw [inv_pow,inv_inv,pow_mul,Real.sq_sqrt hN.le]
  have hMap : (volume : Measure T).map g=ENNReal.ofReal (N^Fintype.card P) • volume := by
    unfold g
    rw [Measure.map_addHaar_smul _ hσ.ne',hDim,hJac,abs_of_nonneg (pow_nonneg hN.le _)]
  have hI : (∫⁻ t in C,F₀ ((σ:ℂ) • t))=
      ENNReal.ofReal (N^Fintype.card P)*(∫⁻ t in E,F₀ t) := by
    rw [← hPre]
    have h := lintegral_map (μ := (volume : Measure T)) (hF₀.indicator hE) hg
    rw [hMap,lintegral_smul_measure,smul_eq_mul,lintegral_indicator hE] at h
    have heq : (fun t ↦ E.indicator F₀ (g t))=(g ⁻¹' E).indicator (fun t ↦ F₀ ((σ:ℂ) • t)) := by
      funext t
      change E.indicator F₀ (g t)=(g ⁻¹' E).indicator (F₀ ∘ g) t
      exact (indicator_comp_right g (s := E) (g := F₀) (x := t)).symm
    rw [heq,lintegral_indicator (hE.preimage hg)] at h
    exact h.symm
  change (ENNReal.ofReal (N/Real.pi))^Fintype.card P*(∫⁻ t in E,F₀ t)=
    ∫⁻ t in C,F₀ ((σ:ℂ) • t) ∂crossoverMicroscopicStrictSchurMeasure k
  unfold crossoverMicroscopicStrictSchurMeasure
  rw [Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul,hI,← mul_assoc,
    ENNReal.ofReal_pow hN.le,← mul_pow,← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le),
    mul_comm (Real.pi⁻¹) N,← div_eq_mul_inv]

theorem ginibreCanonicalMicroscopicSchur_energy_ge_of_not_mem_ball_physical
    (x : X) {H b : ℝ} (hH : 0<H) (hb : 0≤b)
    (hFrame : ∀ i,‖ginibreFramePhysicalPrefix x i‖≤H)
    (d : F→ℂ) (t : T) {W : ℝ} (hW : 0<W) (ht : t∉Metric.closedBall (0:T) b) :
    let σ := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    (b/H)^2≤W*ginibreRingPhysicalSchurCost x ((σ:ℂ) • schurFlagUpperOfSpectral d t) := by
  intro σ
  have hBad : ∃ i,b<‖t i‖ := by
    by_contra! h
    exact ht (mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg hb).mpr h))
  obtain ⟨i,hi⟩ := hBad
  exact (pow_le_pow_left₀ (div_nonneg hb hH.le) (div_le_div_of_nonneg_right hi.le hH.le) 2).trans
    (ginibreCanonicalMicroscopicSchur_coordinate_energy_le x hH hFrame d t hW i)

set_option maxHeartbeats 3800000 in
theorem lintegral_crossoverMicroscopicSchur_clip_error_le_energyTail
    (a : ℂ) (d : F→ℂ) {W : ℝ} (hW : 0<W) (r : ℝ) (x : X) (S : J→M) (Y : J→G)
    (β D : T→ℂ) {R : ℝ} (hR : 0<R) :
    let σ := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    let z (i : F) := a+(σ:ℂ)*d i
    let μ := crossoverMicroscopicStrictSchurMeasure k
    (∀ t,β t*D t=ginibreCanonicalShiftedSchurIntegrand a z W x S Y ((σ:ℂ) • t)) →
    (∀ t,W*ginibreRingPhysicalSchurCost x ((σ:ℂ) • schurFlagUpperOfSpectral d t)<r → ‖D t‖≤R) →
    (∫⁻ t,ENNReal.ofReal ‖β t*(D t-crossoverComplexClip R hR (D t))‖ ∂μ)≤
      ginibreCanonicalSchurEnergyTail a z W r x S Y := by
  intro σ z μ hEq hBound
  let C : Set T := {t | r≤W*ginibreRingPhysicalSchurCost x ((σ:ℂ) • schurFlagUpperOfSpectral d t)}
  let j (t : T) := ENNReal.ofReal ‖ginibreCanonicalShiftedSchurIntegrand a z W x S Y ((σ:ℂ) • t)‖
  let source (t : T) : M := (σ:ℂ) • schurFlagUpperOfSpectral d t
  let ins (t : T) : X×M := (x,source t)
  have hs : Measurable source :=
    (continuous_schurFlagUpperOfSpectral.measurable.comp
      (measurable_const.prodMk measurable_id)).const_smul (σ:ℂ)
  have hi : Measurable ins := measurable_const.prodMk hs
  let cost (p : X×M) := ginibreRingPhysicalSchurCost p.1 p.2
  have hc : Measurable cost := measurable_ginibreRingPhysicalSchurCost
  have hC : MeasurableSet C := measurableSet_le measurable_const
    ((hc.comp hi).const_mul W)
  have hTail : (∫⁻ t in C,j t ∂μ)=ginibreCanonicalSchurEnergyTail a z W r x S Y :=
    (ginibreCanonicalSchurEnergyTail_eq_microscopic a d hW r x S Y).symm
  rw [← hTail,← lintegral_indicator hC]
  apply lintegral_mono
  intro t
  by_cases ht : t∈C
  · rw [indicator_of_mem ht]
    apply ENNReal.ofReal_le_ofReal
    change ‖β t*(D t-crossoverComplexClip R hR (D t))‖≤
      ‖ginibreCanonicalShiftedSchurIntegrand a z W x S Y ((σ:ℂ) • t)‖
    rw [← hEq t,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (by simpa only [sub_zero] using
      (norm_sub_crossoverComplexClip_le_of_norm_le (f:=D t) (g:=0) hR (by simpa only [norm_zero] using hR.le)))
      (norm_nonneg _)
  · have ht' : W*ginibreRingPhysicalSchurCost x ((σ:ℂ) • schurFlagUpperOfSpectral d t)<r := lt_of_not_ge ht
    rw [indicator_of_notMem ht]
    change ENNReal.ofReal ‖β t*(D t-crossoverComplexClip R hR (D t))‖≤0
    rw [crossoverComplexClip_eq_self_of_norm_le hR (hBound t ht'),
      sub_self,mul_zero,norm_zero,ENNReal.ofReal_zero]

end NHBandPoisson
