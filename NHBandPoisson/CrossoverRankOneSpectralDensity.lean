module

public import NHBandPoisson.CrossoverRankOneSchurIntensity
public import NHBandPoisson.CrossoverMovingDensityCalibration

/-! A continuous density of the actual expected spectral count,
with its moving-source limit reduced to weak spectral convergence. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology

namespace NHBandPoisson

def crossoverRankOneRingSize (l k : ℕ) : ℕ := (l+1)*(1+k)

theorem crossoverRankOneRingSize_pos (l k : ℕ) : 0<crossoverRankOneRingSize l k := by
  unfold crossoverRankOneRingSize
  positivity

def crossoverRankOneRingLayout (l k : ℕ) :
    Fin 1 ⊕ Fin (crossoverRankOneRingSize l k-1) ≃ Site (1+k) (l+1) :=
  let hn : (crossoverRankOneRingSize l k-1)+1=(l+1)*(1+k) :=
    Nat.sub_add_cancel (Nat.succ_le_of_lt (crossoverRankOneRingSize_pos l k))
  schurFlagRingLayout hn.symm (Nat.add_comm _ _)

def crossoverRankOneSpectralDensity (l k : ℕ) (a : ℂ) : ℝ :=
  let d := crossoverRankOneRingLayout l k
  let S := schurFlagReindexedRingSupport d
  let q := schurFlagRingPivots d (by omega : 1≤1+k)
  (schurFlagHaarPhysicalDensity S q (6*(((1+k:ℕ):ℝ≥0)))⁻¹ (fun _ ↦ a)).toReal

private theorem schurFlagFiniteDividedDensity_crossoverRankOne_ne_top
    (l k : ℕ) (hL : 3≤l+1) (hW : schurFlagRegularityMinWidth 1≤1+k)
    (a : ℂ) :
    let d := crossoverRankOneRingLayout l k
    let q := schurFlagRingPivots d (by omega : 1≤1+k)
    schurFlagFiniteDividedDensity d q (fun _ ↦ a) ≠ ⊤ := by
  intro d q
  let w := Module.finrank ℝ (HermitianMatrixCoordinates 1)+1+1
  have hw : 6*w≤1+k := hW
  have hSize : Module.finrank ℝ (HermitianMatrixCoordinates 1)<w+1 := by unfold w; omega
  have hH := lintegral_schurFlagHaarCovarianceReciprocal_ne_top d hL hw
    (show 1≤2*w by unfold w; omega) hSize
  exact schurFlagFiniteDividedDensity_ne_top_of_HaarMoment d q (by omega) hH _

theorem continuous_crossoverRankOneSpectralDensity (l k : ℕ)
    (hL : 3≤l+1) (hW : schurFlagRegularityMinWidth 1≤1+k) :
    Continuous (crossoverRankOneSpectralDensity l k) := by
  let d := crossoverRankOneRingLayout l k
  let q := schurFlagRingPivots d (by omega : 1≤1+k)
  let w := Module.finrank ℝ (HermitianMatrixCoordinates 1)+1+1
  have hw : 6*w≤1+k := hW
  have hSize : Module.finrank ℝ (HermitianMatrixCoordinates 1)<w+1 := by unfold w; omega
  have hH := lintegral_schurFlagHaarCovarianceReciprocal_ne_top d hL hw
    (show 1≤2*w by unfold w; omega) hSize
  have hCont := continuous_schurFlagFiniteDividedDensity_of_HaarMoment d q (by omega) hH
  have hd : 1+(crossoverRankOneRingSize l k-1)=(l+1)*(1+k) := by
    rw [Nat.add_comm,Nat.sub_add_cancel (Nat.succ_le_of_lt (crossoverRankOneRingSize_pos l k))]
    rfl
  have hEq (a : ℂ) : crossoverRankOneSpectralDensity l k a=
      (schurFlagFiniteDividedDensity d q (fun _ ↦ a)).toReal := by
    have h := schurFlagHaarPhysicalDensity_eq_finiteFlagFormula d q (by omega) hd (fun _ ↦ a)
    have hv : ‖(Matrix.vandermonde (fun _ : Fin 1 ↦ a)).det‖^2=1 := by simp [Matrix.vandermonde]
    rw [hv,ENNReal.ofReal_one,one_mul] at h
    exact congrArg ENNReal.toReal h
  rw [funext hEq]
  apply continuous_iff_continuousAt.mpr
  intro a
  let g (z : ℂ) : Fin 1→ℂ := fun _ ↦ z
  let F := schurFlagFiniteDividedDensity d q
  have hg : Continuous g := continuous_pi fun _ ↦ continuous_id
  have hF : ContinuousAt (F ∘ g) a := (hCont.comp hg).continuousAt
  have hFin : (F ∘ g) a≠⊤ := schurFlagFiniteDividedDensity_crossoverRankOne_ne_top l k hL hW a
  change ContinuousAt (ENNReal.toReal ∘ (F ∘ g)) a
  exact (ENNReal.continuousAt_toReal hFin).comp hF

set_option maxHeartbeats 1700000 in
theorem expectedSpectrum_crossoverRankOne_eq_withDensity (l k : ℕ)
    (hL : 3≤l+1) (hW : schurFlagRegularityMinWidth 1≤1+k) :
    expectedSpectrum (matrixLaw (1+k) (l+1)) =
      (volume : Measure ℂ).withDensity (fun a ↦ ENNReal.ofReal (crossoverRankOneSpectralDensity l k a)) := by
  let N := crossoverRankOneRingSize l k
  have hN : (l+1)*(1+k)=(N-1)+1 :=
    (Nat.sub_add_cancel (Nat.succ_le_of_lt (crossoverRankOneRingSize_pos l k))).symm
  have hm : 1+(N-1)=(N-1)+1 := Nat.add_comm _ _
  let d := crossoverRankOneRingLayout l k
  let q := schurFlagRingPivots d (by omega : 1≤1+k)
  let H := schurFlagHaarPhysicalDensity (schurFlagReindexedRingSupport d) q
    (6*(((1+k:ℕ):ℝ≥0)))⁻¹
  have hH : Measurable H := measurable_schurFlagHaarPhysicalDensity _ _ _
  have h₀ := bandSpectralFactorialIntensity_eq_withDensity_haarSchur hN hm
    (by omega : 0<1+k) (by omega : 1≤1+k)
  change bandSpectralFactorialIntensity (matrixLaw (1+k) (l+1)) 1 1 0=
    (volume : Measure (Fin 1→ℂ)).withDensity H at h₀
  rw [← bandSpectralFactorialIntensity_one_map_eval,h₀]
  apply Measure.ext_of_lintegral _
  intro f hf
  let e := MeasurableEquiv.funUnique (Fin 1) ℂ
  have he : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℂ
  let D (a : ℂ) := ENNReal.ofReal (crossoverRankOneSpectralDensity l k a)
  have hD : Measurable D := (continuous_crossoverRankOneSpectralDensity l k hL hW).measurable.ennreal_ofReal
  change (∫⁻ a, f a ∂((volume : Measure (Fin 1→ℂ)).withDensity H).map e)=
    ∫⁻ a, f a ∂(volume : Measure ℂ).withDensity D
  rw [lintegral_map hf e.measurable]
  change (∫⁻ z,(f ∘ e) z ∂(volume : Measure (Fin 1→ℂ)).withDensity H)=_
  rw [lintegral_withDensity_eq_lintegral_mul _ hH (hf.comp e.measurable),
    lintegral_withDensity_eq_lintegral_mul _ hD hf,← he.lintegral_comp (hD.mul hf)]
  apply lintegral_congr
  intro z
  have hz : (fun _ : Fin 1 ↦ e z)=z := e.symm_apply_apply z
  have hFin : H z ≠ ⊤ := by
    have h := schurFlagHaarPhysicalDensity_eq_finiteFlagFormula d q (by omega)
      (hm.trans hN.symm) z
    have hv : ‖(Matrix.vandermonde z).det‖^2=1 := by simp [Matrix.vandermonde]
    change H z=_ at h
    rw [h,hv,ENNReal.ofReal_one,one_mul,← hz]
    exact schurFlagFiniteDividedDensity_crossoverRankOne_ne_top l k hL hW (e z)
  have hE : D (e z)=H z := by
    change ENNReal.ofReal (H (fun _ ↦ e z)).toReal=H z
    rw [hz,ENNReal.ofReal_toReal hFin]
  change H z*f (e z)=D (e z)*f (e z)
  rw [hE]

theorem coe_crossoverRankOneSpectralDensity_eq_pinned {δ : ℝ}
    (hδ : 0<δ) (hδ₁ : δ≤1) (l k : ℕ) (hL : 3≤l+1)
    (hW : schurFlagRegularityMinWidth 1≤1+k) (a : ℂ) (ha : δ≤1-‖a‖^2) {ε : ℝ}
    (hTop : ∀ (j : ℤ) (D : Finset (Fin (l+1))),
      (∫⁻ z, crossoverPinnedPhysicalRankOneDefectDensity j ε D k a z) ≠ ⊤) :
    (crossoverRankOneSpectralDensity l k a:ℂ) =
      (((crossoverRankOneRingSize l k:ℕ):ℝ)/Real.pi:ℂ) *
        crossoverRankOnePinnedWindingIntegral l k a (fun _ ↦ 1) := by
  let d := crossoverRankOneRingLayout l k
  let q := schurFlagRingPivots d (by omega : 1≤1+k)
  have h := toReal_schurFlagHaarPhysicalDensity_rankOne_eq_pinned hδ hδ₁ hL d q a ha hTop
    (schurFlagFiniteDividedDensity_crossoverRankOne_ne_top l k hL hW a)
  have hSize : crossoverRankOneRingSize l k=(k+1)*(l+1) := by
    unfold crossoverRankOneRingSize
    rw [Nat.add_comm 1 k,Nat.mul_comm]
  rw [hSize]
  exact h

set_option maxHeartbeats 2200000 in
/-- The first spectral intensity per eigenvalue converges at every
moving bulk source when the expected empirical spectrum has the
unit-disk weak limit. The scalar Schur prefactor is evaluated exactly. -/
theorem tendsto_crossoverRankOneSpectralDensity_of_weak
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ → ℕ)
    (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n, 3≤l n+1)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((k n+1:ℕ):ℝ)) atTop (𝓝 τ))
    (hWeak : ∀ φ : ℂ → ℝ, LipschitzWith 1 φ → HasCompactSupport φ →
      tsupport φ⊆Metric.ball 0 1 → (∀ z, 0≤φ z ∧ φ z≤1) →
      Tendsto (fun n ↦ (∫ z, φ z ∂expectedSpectrum (matrixLaw (1+k n) (l n+1)))/
        (crossoverRankOneRingSize (l n) (k n):ℝ)) atTop (𝓝 (Real.pi⁻¹*∫ z, φ z)))
    (a : ℕ → ℂ) (x : ℂ) (hx : ‖x‖<1) (ha : Tendsto a atTop (𝓝 x)) :
    Tendsto (fun n ↦ crossoverRankOneSpectralDensity (l n) (k n) (a n)/
      (crossoverRankOneRingSize (l n) (k n):ℝ)) atTop (𝓝 Real.pi⁻¹) := by
  let N (n : ℕ) : ℝ := crossoverRankOneRingSize (l n) (k n)
  let C (n : ℕ) : Prop := schurFlagRegularityMinWidth 1≤1+k n
  let F (n : ℕ) (z : ℂ) := if C n then crossoverRankOneSpectralDensity (l n) (k n) z/N n else 0
  have hC : ∀ᶠ n in atTop, C n := (hk.eventually_ge_atTop _).mono fun n hn ↦
    hn.trans (Nat.le_add_left _ _)
  have hF (n : ℕ) : Continuous (F n) := by
    by_cases h : C n
    · simpa only [F,ite_eq_left h] using
        (continuous_crossoverRankOneSpectralDensity _ _ (hLen n) h).div_const (N n)
    · simpa only [F,ite_eq_right h] using (continuous_const : Continuous (fun _ : ℂ ↦ (0:ℝ)))
  let δ := (1-‖x‖^2)/2
  have hxq : ‖x‖^2<1 := by nlinarith only [norm_nonneg x,hx]
  have hδ : 0<δ := half_pos (sub_pos.mpr hxq)
  have hδ₁ : δ≤1 := by unfold δ; nlinarith only [sq_nonneg ‖x‖]
  have hA : δ<1-‖x‖^2 := half_lt_self (sub_pos.mpr hxq)
  have hSeq (i : ℕ → ℕ) (v : ℕ → ℂ) (hi : Tendsto i atTop atTop) (hv : Tendsto v atTop (𝓝 x)) :
      ∃ p, Tendsto (fun n ↦ F (i n) (v n)) atTop (𝓝 p) := by
    let u (n : ℕ) := if δ≤1-‖v n‖^2 then v n else x
    have hPatch : u=ᶠ[atTop] v := by
      have h : Continuous (fun z : ℂ ↦ 1-‖z‖^2) := continuous_const.sub (continuous_norm.pow 2)
      have hEvent : ∀ᶠ n in atTop, δ<1-‖v n‖^2 :=
        ((h.tendsto x).comp hv).eventually (Ioi_mem_nhds hA)
      filter_upwards [hEvent] with n hn
      exact ite_eq_left hn.le
    have hu : Tendsto u atTop (𝓝 x) := hv.congr' hPatch.symm
    have hBulk (n : ℕ) : δ≤1-‖u n‖^2 := by unfold u; split_ifs; assumption; exact hA.le
    obtain ⟨d,hd,H⟩ := exists_tendsto_crossoverRankOnePinnedPalmIntegral hδ hδ₁ hτ u x hu hA.le hBulk
      (l∘i) (k∘i) (hl.comp hi) (hk.comp hi) (fun n ↦ hLen (i n)) (hAspect.comp hi)
    let T := (3*τ/(2*(1-‖x‖^2))).toNNReal
    have hT : 0<T := Real.toNNReal_pos.mpr (div_pos (mul_pos (by norm_num) hτ)
      (mul_pos (by norm_num) (sub_pos.mpr hxq)))
    let : IsProbabilityMeasure (crossoverRankOnePalmProfileLaw T) :=
      isProbabilityMeasure_crossoverRankOnePalmProfileLaw hT
    have hU := H (fun _ ↦ 1) continuous_const zero_le_one (fun _ ↦ by simp)
    change Tendsto (fun n ↦ crossoverRankOnePinnedWindingIntegral (l (i n)) (k (i n)) (u n) (fun _ ↦ 1))
      atTop (𝓝 ((d:ℂ)*(∫ _ , 1 ∂crossoverRankOnePalmProfileLaw T))) at hU
    simp only [integral_const,probReal_univ,one_smul,mul_one] at hU
    have hR := (Complex.continuous_re.tendsto (d:ℂ)).comp hU
    have hLim := hR.const_mul Real.pi⁻¹
    refine ⟨Real.pi⁻¹*d,hLim.congr' ?_⟩
    obtain ⟨ε,hε,K,hK⟩ := exists_crossoverPinnedPhysicalRankOneDefectDensity_ne_top hδ hδ₁
    filter_upwards [hPatch,hi.eventually hC,(hk.comp hi).eventually_ge_atTop K] with n hn hcn hkn
    have hEq := coe_crossoverRankOneSpectralDensity_eq_pinned hδ hδ₁ (l (i n)) (k (i n))
      (hLen (i n)) hcn (u n) (hBulk n) (fun j D ↦ hK _ hkn (hLen (i n)) (u n) (hBulk n) ε ⟨hε,le_rfl⟩ D j)
    have hr := congrArg Complex.re hEq
    have hN : 0<N (i n) := Nat.cast_pos.mpr (crossoverRankOneRingSize_pos _ _)
    change _=F (i n) (v n)
    unfold F
    rw [ite_eq_left hcn,← hn]
    have hScale : (((crossoverRankOneRingSize (l (i n)) (k (i n)):ℕ):ℝ):ℂ)/Real.pi =
        ((N (i n)/Real.pi:ℝ):ℂ) := by rw [Complex.ofReal_div]
    rw [hScale] at hr
    simp only [Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero] at hr
    rw [hr]
    change _= (N (i n)/Real.pi*_)/N (i n)
    field_simp [hN.ne',Real.pi_pos.ne']
    rfl
  obtain ⟨p,hp⟩ := exists_tendsto_crossoverMovingSource_joint F x hSeq
  have hCal : p=Real.pi⁻¹ := by
    have hxU : x∈Metric.ball (0:ℂ) 1 := by rw [Metric.mem_ball,dist_zero_right]; exact hx
    apply crossoverMovingDensityCalibration Metric.isOpen_ball hxU F hF p _ hp
    intro φ hφ hComp hS hBd
    refine (hWeak φ hφ hComp hS hBd).congr' ?_
    filter_upwards [hC] with n hn
    rw [expectedSpectrum_crossoverRankOne_eq_withDensity _ _ (hLen n) hn,
      integral_withDensity_eq_integral_toReal_smul
        ((continuous_crossoverRankOneSpectralDensity _ _ (hLen n) hn).measurable.ennreal_ofReal)
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),← integral_div]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro z
    have hPos : 0≤crossoverRankOneSpectralDensity (l n) (k n) z := ENNReal.toReal_nonneg
    change (ENNReal.ofReal (crossoverRankOneSpectralDensity (l n) (k n) z)).toReal • φ z / N n=φ z*F n z
    simp only [F,ite_eq_left hn,ENNReal.toReal_ofReal hPos,smul_eq_mul]
    ring
  rw [hCal] at hp
  have hMoving := hp.comp (tendsto_id.prodMk ha)
  refine hMoving.congr' ?_
  filter_upwards [hC] with n hn
  exact ite_eq_left hn

end NHBandPoisson
