module

public import NHBandPoisson.RingRadialDensityComparison
public import NHBandPoisson.BulkMeanDensityLimit
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Transfer a uniform lower bound for the radial spectral tail in the
reference ring to a lower bound for the limiting bulk density. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace NHBandPoisson

variable {W ℓ : ℕ}

set_option maxHeartbeats 950000 in
theorem le_finiteRingDensity_toReal_of_marked_test_comparison
    {δ A C : ℝ} (hW : 0<W) (hℓ : 0<ℓ) (hA : 0<A) (hC : 0<C)
    {g : ℂ → ℝ≥0∞}
    (hLower : ∀ z∈bulk δ, ENNReal.ofReal A≤g z)
    (hComp : ∀ {f : ℂ → ℝ≥0∞}, Measurable f → (∀ z, z∉bulk δ → f z=0) →
      (∫⁻ z, g z*f z)≤ENNReal.ofReal C*(∫⁻ z, finiteRingDensity W ℓ z*f z))
    (z : ℂ) (hz : ‖z‖^2<1-δ) :
    A/C≤(finiteRingDensity W ℓ z).toReal := by
  by_contra! h
  let D (w : ℂ) := (finiteRingDensity W ℓ w).toReal
  let t := (D z+A/C)/2
  have hDt : D z<t := by dsimp only [t]; linarith
  have ht : t<A/C := by dsimp only [t]; linarith
  have ht₀ : 0≤t := ENNReal.toReal_nonneg.trans hDt.le
  let S : Set ℂ := {w | ‖w‖^2<1-δ}∩{w | D w<t}
  have hS : IsOpen S := (isOpen_lt (continuous_norm.pow 2) continuous_const).inter
    (isOpen_lt (continuous_finiteRingDensity_toReal hW hℓ) continuous_const)
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp hS z ⟨hz,hDt⟩
  let U := Metric.ball z r
  let f : ℂ → ℝ≥0∞ := U.indicator 1
  have hU : MeasurableSet U := Metric.isOpen_ball.measurableSet
  have hVol₀ : volume U≠0 := (Metric.measure_ball_pos volume z hr).ne'
  have hVol₁ : volume U≠⊤ := measure_ball_lt_top.ne
  have hf : Measurable f := measurable_const.indicator hU
  have hSupp (w : ℂ) (hw : w∉bulk δ) : f w=0 := by
    apply Set.indicator_of_notMem
    intro hMem
    apply hw
    change ‖w‖^2≤1-δ
    exact (hBall hMem).1.le
  have hInd (k : ℂ → ℝ≥0∞) (w : ℂ) : k w*f w=U.indicator k w := by
    by_cases hw : w∈U <;> simp [f,hw]
  have hTest := hComp hf hSupp
  simp_rw [hInd] at hTest
  rw [lintegral_indicator hU,lintegral_indicator hU] at hTest
  have hL : ENNReal.ofReal A*volume U≤∫⁻ w in U, g w := by
    rw [← Measure.restrict_apply_univ,← lintegral_const]
    apply setLIntegral_mono' hU
    intro w hw
    apply hLower w
    change ‖w‖^2≤1-δ
    exact (hBall hw).1.le
  have hR : (∫⁻ w in U, finiteRingDensity W ℓ w)≤ENNReal.ofReal t*volume U := by
    rw [← Measure.restrict_apply_univ,← lintegral_const]
    apply setLIntegral_mono' hU
    intro w hw
    have hFin : finiteRingDensity W ℓ w≠⊤ :=
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast (Nat.mul_pos hW hℓ).ne'))
        (gaussianSpectrumDensity_ne_top _ (traceShiftVariance_pos hW hℓ) w)
    rw [← ENNReal.ofReal_toReal hFin]
    exact ENNReal.ofReal_le_ofReal (hBall hw).2.le
  have hBound : ENNReal.ofReal A*volume U≤ENNReal.ofReal (C*t)*volume U := by
    rw [ENNReal.ofReal_mul hC.le,mul_assoc]
    exact hL.trans (hTest.trans (mul_le_mul' le_rfl hR))
  have hLe := (ENNReal.mul_le_mul_iff_left hVol₀ hVol₁).mp hBound
  have hLe' : A≤C*t := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le ht₀)).mp hLe
  exact (not_le_of_gt ((lt_div_iff₀ hC).mp ht)) (by simpa only [mul_comm t C] using hLe')

/-- The global input only needs a positive fraction of eigenvalues outside
one bulk circle in the reference rings of length W squared. -/
def ReferenceRingRadialTail (δ : ℝ) : Prop :=
  ∃ a : ℝ, 0<a ∧ ∀ᶠ W : ℕ in atTop,
    a≤(expectedSpectrum (matrixLaw W (W^2))).real {w : ℂ | Real.sqrt (1-δ)<‖w‖}/
      ((W*(W^2):ℕ):ℝ)

set_option maxHeartbeats 1000000 in
theorem eventually_bulkMeanDensityLimit_pos_of_referenceRingRadialTail {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ<1) (hTail : ReferenceRingRadialTail (δ/2)) :
    ∃ a : ℝ, 0<a ∧ ∀ᶠ W : ℕ in atTop, ∀ z∈bulk δ, a≤bulkMeanDensityLimit W z := by
  let β := δ/2
  have hβ : 0<β := by dsimp [β]; linarith
  have hβ' : β<1 := by dsimp [β]; linarith
  obtain ⟨B,W₀,hB,hW₀,hCmp⟩ := exists_lintegral_ringMarkedDensity_one_le_finiteRingDensity 2 β hβ hβ'
  obtain ⟨a,ha,hr⟩ := hTail
  let A := a/Real.pi
  have hA : 0<A := div_pos ha Real.pi_pos
  obtain ⟨C,hC,c,hc,hRate⟩ := exists_bulkMeanDensityLimit_rate hδ hδ'
  have hExp : Tendsto (fun W : ℕ ↦ C*(W:ℝ)^636*Real.exp (-c*(W:ℝ))) atTop (𝓝 0) := by
    have q := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (636:ℕ) c hc).const_mul C).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def,mul_zero,mul_assoc,Real.rpow_natCast] using q
  refine ⟨A/B/2,by positivity,?_⟩
  filter_upwards [hr,eventually_ge_atTop W₀,hExp.eventually
    (gt_mem_nhds (show 0<A/B/2 by positivity))] with W hW hlarge herr z hz
  have hw : 4≤W := hW₀.trans hlarge
  have hw' : 0<W := by omega
  have hl : 6≤W^2 := by nlinarith
  have hl' : 0<W^2 := by positivity
  let n := W-2
  let k := W^2-1
  have hn : n+2=W := by omega
  have hk : k+1=W^2 := by omega
  let g (z : ℂ) := boxMarkedDensity
    (fun p : Site W (W^2) × Site W (W^2) ↦ Adjacent p.1.1 p.2.1) (fun _ ↦ 1) z
  have hLower (w : ℂ) (hwβ : w∈bulk β) : ENNReal.ofReal A≤g w := by
    have hwβ' : ‖w‖^2≤1-β := hwβ
    have hwRadius : ‖w‖≤Real.sqrt (1-β) := by
      apply (Real.le_sqrt (norm_nonneg _) (by linarith)).mpr
      exact hwβ'
    let μ := expectedSpectrum (matrixLaw W (W^2))
    let U : Set ℂ := {x | Real.sqrt (1-β)<‖x‖}
    let V : Set ℂ := {x | ‖w‖<‖x‖}
    have hμ : μ.real U≤μ.real V := measureReal_mono (fun _ hx ↦ hwRadius.trans_lt hx)
    have hN : (0:ℝ)<((W*(W^2):ℕ):ℝ) := by positivity
    have hL : A≤μ.real V/Real.pi/((W*(W^2):ℕ):ℝ) := by
      calc
        _ ≤ (μ.real U/((W*(W^2):ℕ):ℝ))/Real.pi :=
          div_le_div_of_nonneg_right hW Real.pi_pos.le
        _ ≤ (μ.real V/((W*(W^2):ℕ):ℝ))/Real.pi :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hμ hN.le) Real.pi_pos.le
        _ = _ := by simp only [div_eq_mul_inv]; ac_rfl
    unfold g
    rw [ringMarkedDensity_one_eq_spectralTail hw' hl']
    apply (ENNReal.ofReal_le_ofReal hL).trans_eq
    rw [ENNReal.ofReal_div_of_pos hN,div_eq_mul_inv,ENNReal.ofReal_natCast,mul_comm]
  have hComp {f : ℂ → ℝ≥0∞} (hf : Measurable f) (hf' : ∀ w, w∉bulk β → f w=0) :
      (∫⁻ w, g w*f w)≤ENNReal.ofReal B*(∫⁻ w, finiteRingDensity W (W^2) w*f w) := by
    have h := hCmp n k (by simpa only [hn] using hlarge)
      (by simpa only [hk] using (show 4≤W^2 by omega))
      (by rw [hn,hk]) hf hf'
    have hTransfer (u v : ℕ) (hu : n+2=u) (hv : k+1=v) :
        (∫⁻ w, boxMarkedDensity (fun p : Site u v × Site u v ↦ Adjacent p.1.1 p.2.1) (fun _ ↦ 1) w*f w)≤
          ENNReal.ofReal B*(∫⁻ w, finiteRingDensity u v w*f w) := by
      subst u
      subst v
      exact h
    exact hTransfer W (W^2) hn hk
  have hz' : ‖z‖^2<1-β := by
    have h : ‖z‖^2≤1-δ := hz
    dsimp [β]
    linarith
  have hFinite := le_finiteRingDensity_toReal_of_marked_test_comparison hw' hl' hA hB hLower
    (fun {_} hf hf' ↦ hComp hf hf') z hz'
  have hD := hRate W hw' (W^2) hl z hz
  have he : -c*(((W^2:ℕ):ℝ))/W = -c*(W:ℝ) := by
    rw [Nat.cast_pow,pow_two]
    field_simp
  rw [he] at hD
  have hd := (abs_le.mp hD).2
  change C*(W:ℝ)^636*Real.exp (-c*(W:ℝ))<A/B/2 at herr
  linarith only [hFinite,hd,herr]

end NHBandPoisson
