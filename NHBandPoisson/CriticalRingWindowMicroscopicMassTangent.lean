module

public import NHBandPoisson.CriticalRingWindowProfileLogEdge
public import NHBandPoisson.RingGeometricDeficitMicroscopicExpansion

/-! The microscopic mass increment converges jointly with the full
profile to the initial mass times an independent Gaussian. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)

theorem quadraticRingSiteTime_zero_eq (k : ℕ) :
    quadraticRingSiteTime (0:Fin (k+1)) = 0 := by
  apply Subtype.ext
  simp [quadraticRingSiteTime]

theorem ae_ringWindowScaledMassProbability_eval_pos {W : ℕ}
    (k : ℕ) (left : Bool) (U : Set ℂ) (t : unitInterval) :
    ∀ᵐ f ∂(ringWindowScaledMassProbability (W := W) k left U : Measure Path), 0 < f t := by
  let a := Real.sqrt (((k+1:ℕ):ℝ)/(W:ℝ))
  let G := ringScaledBlockMassPath (k+1) a
  have hG := (continuous_ringScaledBlockMassPath (Nat.succ_pos k) a).measurable
  rw [ringWindowScaledMassProbability_eq_map,ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff (f := G) hG.aemeasurable
    (measurableSet_lt measurable_const (continuous_eval_const t).measurable)).mpr
  exact ae_of_all _ fun f ↦ ringScaledBlockMassPath_pos (Nat.succ_pos k) a f t

theorem mass_mul_scaledExpFirstDifference_log_sub {c x y : ℝ}
    (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) :
    x*scaledExpFirstDifference c 1 (c*(Real.log y-Real.log x)) = c*(y-x) := by
  have h : 1*(c*(Real.log y-Real.log x))/c = Real.log y-Real.log x := by
    field_simp [hc.ne']
  unfold scaledExpFirstDifference
  rw [h,Real.exp_sub,Real.exp_log hy,Real.exp_log hx]
  field_simp [hx.ne']

theorem tendsto_scaledExpFirstDifference_one_of_tendsto_atTop {c z : ℕ → ℝ} {t : ℝ}
    (hc : Tendsto c atTop atTop) (hz : Tendsto z atTop (𝓝 t)) :
    Tendsto (fun n ↦ scaledExpFirstDifference (c n) 1 (z n)) atTop (𝓝 t) := by
  let R := |t|+1
  let D (n : ℕ) := scaledExpFirstDifference (c n) 1 (z n)-z n
  have hR : 0 < R := by unfold R; positivity
  have hZ := hz.abs.eventually (Iio_mem_nhds (lt_add_one |t|))
  have hErr : Tendsto (fun n ↦ R^2/c n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,Function.comp_def,mul_zero] using
      (tendsto_inv_atTop_zero.comp hc).const_mul (R^2)
  have hAbs : Tendsto (fun n ↦ |D n|) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hErr
    filter_upwards [hZ,hc.eventually_ge_atTop R] with n hn hn'
    have h := abs_scaledExpFirstDifference_sub_le (hR.trans_le hn') (zero_le_one : (0:ℝ) ≤ 1)
      le_rfl (show |z n| ≤ R from hn.le) hn'
    simpa only [one_mul,D] using h
  have hD : Tendsto D atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    simpa only [Real.dist_eq,sub_zero,abs_abs] using Metric.tendsto_nhds.mp hAbs ε hε
  have h := hD.add hz
  rw [zero_add] at h
  exact h.congr fun n ↦ sub_add_cancel _ _

def ringProfileScaledMassIncrement (k : ℕ) (W : ℝ) (f : Path) : ℝ :=
  Real.sqrt W*(f (quadraticRingSiteTime (1:Fin (k+1)))-f 0)

theorem continuous_ringProfileScaledMassIncrement (k : ℕ) (W : ℝ) :
    Continuous (ringProfileScaledMassIncrement k W) :=
  ((continuous_eval_const _).sub (continuous_eval_const _)).const_mul _

def ringWindowMassProfileIncrementProbability {W : ℕ} (k : ℕ) (left : Bool) (U : Set ℂ) :
    ProbabilityMeasure (Path × ℝ) :=
  (ringWindowScaledMassProbability (W := W) k left U).map
    (fun f ↦ (f,ringProfileScaledMassIncrement k (W:ℝ) f))

def ringMicroscopicMassTangentReadout (p : Path × ℝ) : Path × ℝ :=
  (p.1,p.1 0*p.2)

theorem continuous_ringMicroscopicMassTangentReadout :
    Continuous ringMicroscopicMassTangentReadout :=
  continuous_fst.prodMk (((continuous_eval_const _).comp continuous_fst).mul continuous_snd)

theorem ringWindowMassProfileIncrementProbability_eq_map
    {W : ℕ} (hW : 0 < W) (k : ℕ) (left : Bool) (U : Set ℂ) :
    ringWindowMassProfileIncrementProbability (W := W) k left U =
      (ringWindowMassProfileLogEdgeProbability (W := W) k left U).map
        (fun p ↦ (p.1,p.1 0*scaledExpFirstDifference (Real.sqrt (W:ℝ)) 1 p.2)) := by
  apply ProbabilityMeasure.toMeasure_injective
  let μ := (ringWindowScaledMassProbability (W := W) k left U : Measure Path)
  let Z := ringPathScaledLogEdge k (W:ℝ) 0
  let G (p : Path × ℝ) := (p.1,p.1 0*scaledExpFirstDifference (Real.sqrt (W:ℝ)) 1 p.2)
  let F (f : Path) := (f,Z f)
  let X (f : Path) := (f,ringProfileScaledMassIncrement k (W:ℝ) f)
  have hF : Measurable F := measurable_id.prodMk (measurable_ringPathScaledLogEdge _ _ _)
  have hG : Measurable G := by
    apply Continuous.measurable
    exact continuous_fst.prodMk (((continuous_eval_const _).comp continuous_fst).mul
      ((Real.continuous_exp.comp ((continuous_snd.const_mul 1).div_const _)).sub continuous_const |>.const_mul _))
  change μ.map X = (μ.map F).map G
  rw [Measure.map_map hG hF]
  apply Measure.map_congr
  filter_upwards [ae_ringWindowScaledMassProbability_eval_pos (W := W) k left U 0,
    ae_ringWindowScaledMassProbability_eval_pos (W := W) k left U (quadraticRingSiteTime (1:Fin (k+1)))] with f h₀ h₁
  have hZ : Z f = Real.sqrt (W:ℝ)*(Real.log (f (quadraticRingSiteTime (1:Fin (k+1))))-Real.log (f 0)) := by
    unfold Z ringPathScaledLogEdge ringScaledLogMassEdge
    simp only [finRotate_apply_zero,quadraticRingSiteTime_zero_eq]
  change (f,ringProfileScaledMassIncrement k (W:ℝ) f) =
    (f,f 0*scaledExpFirstDifference (Real.sqrt (W:ℝ)) 1 (Z f))
  rw [hZ,mass_mul_scaledExpFirstDifference_log_sub (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hW)) h₀ h₁]
  rfl

set_option maxHeartbeats 9500000 in
theorem tendsto_ringWindowMassProfileIncrementProbability_of_profileLimit
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1)
    (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 < A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : ℕ → Bool) {Q : ProbabilityMeasure Path}
    (hQ : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n))
      atTop (𝓝 Q)) :
    Tendsto (fun n ↦ ringWindowMassProfileIncrementProbability (W := m n+2) (k n) (left n) (U n))
      atTop (𝓝 ((Q.prod nearOriginRingMicroscopicGaussianProbability).map ringMicroscopicMassTangentReadout)) := by
  have h := tendsto_ringWindowMassProfileLogEdgeProbability_of_profileLimit
    m k hk hK hWidth hA₀ hA hLower hUpper r hr hr' hRadius U hU hSub hCount left hQ
  let c (n : ℕ) := Real.sqrt ((m n+2:ℕ):ℝ)
  let F (n : ℕ) (p : Path × ℝ) := (p.1,p.1 0*scaledExpFirstDifference (c n) 1 p.2)
  have hc : Tendsto c atTop atTop := Real.tendsto_sqrt_atTop.comp hWidth
  have hF (n : ℕ) : Continuous (F n) := continuous_fst.prodMk
    (((continuous_eval_const _).comp continuous_fst).mul
      ((Real.continuous_exp.comp ((continuous_snd.const_mul 1).div_const _)).sub continuous_const |>.const_mul _))
  have hSeq (ψ : ℕ → ℕ) (hψ : Tendsto ψ atTop atTop) {p : ℕ → Path × ℝ} {q : Path × ℝ}
      (hp : Tendsto p atTop (𝓝 q)) :
      Tendsto (fun n ↦ F (ψ n) (p n)) atTop (𝓝 (ringMicroscopicMassTangentReadout q)) := by
    have hf := continuous_fst.continuousAt.tendsto.comp hp
    have hz := continuous_snd.continuousAt.tendsto.comp hp
    exact hf.prodMk_nhds (((continuous_eval_const (0:unitInterval)).continuousAt.tendsto.comp hf).mul
      (tendsto_scaledExpFirstDifference_one_of_tendsto_atTop (hc.comp hψ) hz))
  have hT := tendsto_probabilityMeasure_map_of_varying_readout h F (fun n ↦ (hF n).measurable)
    _ continuous_ringMicroscopicMassTangentReadout hSeq
  exact hT.congr fun n ↦ (ringWindowMassProfileIncrementProbability_eq_map
    (show 0 < m n+2 by omega) (k n) (left n) (U n)).symm

end NHBandPoisson
