module

public import NHBandPoisson.CriticalRingWindowProfileLogMassChord
public import NHBandPoisson.CriticalRingWindowMicroscopicMassTangent

/-! The mesoscopic mass difference converges jointly with the full profile
to the initial mass times a centered Gaussian of variance 3/2. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)

def ringProfileScaledMassChord (k : ℕ) (W : ℝ) (j : Fin (k+1)) (f : Path) : ℝ :=
  (Real.sqrt W/Real.sqrt (j.val:ℝ))*(f (quadraticRingSiteTime j)-f 0)

theorem continuous_ringProfileScaledMassChord (k : ℕ) (W : ℝ) (j : Fin (k+1)) :
    Continuous (ringProfileScaledMassChord k W j) :=
  ((continuous_eval_const _).sub (continuous_eval_const _)).const_mul _

def ringWindowMassProfileMassChordProbability {W : ℕ} (k : ℕ) (left : Bool) (U : Set ℂ) (j : Fin (k+1)) :
    ProbabilityMeasure (Path × ℝ) :=
  (ringWindowScaledMassProbability (W := W) k left U).map
    (fun f ↦ (f,ringProfileScaledMassChord k (W:ℝ) j f))

theorem ringWindowMassProfileMassChordProbability_eq_map
    {W : ℕ} (hW : 0 < W) (k : ℕ) (left : Bool) (U : Set ℂ) (j : Fin (k+1)) (hj : 0 < j.val) :
    ringWindowMassProfileMassChordProbability (W := W) k left U j =
      (ringWindowMassProfileLogMassChordProbability (W := W) k left U j).map
        (fun p ↦ (p.1,p.1 0*scaledExpFirstDifference (Real.sqrt (W:ℝ)/Real.sqrt (j.val:ℝ)) 1 p.2)) := by
  apply ProbabilityMeasure.toMeasure_injective
  let μ := (ringWindowScaledMassProbability (W := W) k left U : Measure Path)
  let Z := ringPathScaledLogMassChord k (W:ℝ) j
  let G (p : Path × ℝ) := (p.1,p.1 0*scaledExpFirstDifference (Real.sqrt (W:ℝ)/Real.sqrt (j.val:ℝ)) 1 p.2)
  let F (f : Path) := (f,Z f)
  let X (f : Path) := (f,ringProfileScaledMassChord k (W:ℝ) j f)
  have hF : Measurable F := measurable_id.prodMk (measurable_ringPathScaledLogMassChord _ _ _)
  have hG : Measurable G := by
    apply Continuous.measurable
    exact continuous_fst.prodMk (((continuous_eval_const _).comp continuous_fst).mul
      ((Real.continuous_exp.comp ((continuous_snd.const_mul 1).div_const _)).sub continuous_const |>.const_mul _))
  change μ.map X = (μ.map F).map G
  rw [Measure.map_map hG hF]
  apply Measure.map_congr
  filter_upwards [ae_ringWindowScaledMassProbability_eval_pos (W := W) k left U 0,
    ae_ringWindowScaledMassProbability_eval_pos (W := W) k left U (quadraticRingSiteTime j)] with f h₀ h₁
  have hZ : Z f = (Real.sqrt (W:ℝ)/Real.sqrt (j.val:ℝ))*(Real.log (f (quadraticRingSiteTime j))-Real.log (f 0)) := by
    unfold Z ringPathScaledLogMassChord ringScaledLogMassChord
    simp only [zero_add,quadraticRingSiteTime_zero_eq]
  change (f,ringProfileScaledMassChord k (W:ℝ) j f) =
    (f,f 0*scaledExpFirstDifference (Real.sqrt (W:ℝ)/Real.sqrt (j.val:ℝ)) 1 (Z f))
  have hc : 0 < Real.sqrt (W:ℝ)/Real.sqrt (j.val:ℝ) :=
    div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hW)) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hj))
  rw [hZ,mass_mul_scaledExpFirstDifference_log_sub hc h₀ h₁]
  rfl

set_option maxHeartbeats 9500000 in
theorem tendsto_ringWindowMassProfileMassChordProbability_of_profileLimit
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
    (j : ∀ n, Fin (k n+1)) (hj : ∀ n, 0 < (j n).val)
    (hArc : Tendsto (fun n ↦ (j n).val) atTop atTop)
    (hRate : Tendsto (fun n ↦ ((j n).val:ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0))
    (left : ℕ → Bool) {Q : ProbabilityMeasure Path}
    (hQ : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n))
      atTop (𝓝 Q)) :
    Tendsto (fun n ↦ ringWindowMassProfileMassChordProbability (W := m n+2) (k n) (left n) (U n) (j n))
      atTop (𝓝 ((Q.prod nearOriginRingMesoscopicGaussianProbability).map ringMicroscopicMassTangentReadout)) := by
  have h := tendsto_ringWindowMassProfileLogMassChordProbability_of_profileLimit
    m k hk hK hWidth hA₀ hA hLower hUpper r hr hr' hRadius U hU hSub hCount j hj hArc hRate left hQ
  let c (n : ℕ) := Real.sqrt ((m n+2:ℕ):ℝ)/Real.sqrt ((j n).val:ℝ)
  let F (n : ℕ) (p : Path × ℝ) := (p.1,p.1 0*scaledExpFirstDifference (c n) 1 p.2)
  have hW (n : ℕ) : 0 < ((m n+2:ℕ):ℝ) := by positivity
  let d (n : ℕ) := Real.sqrt (((j n).val:ℝ)/((m n+2:ℕ):ℝ))
  have hd : Tendsto d atTop (𝓝[>] 0) := by
    apply tendsto_inf.mpr
    refine ⟨?_,tendsto_principal.mpr (Eventually.of_forall fun n ↦ ?_)⟩
    · have ht := (Real.continuous_sqrt.tendsto 0).comp
        hRate
      simpa only [Real.sqrt_zero,Function.comp_def,d] using ht
    · exact Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr (hj n)) (hW n))
  have hc : Tendsto c atTop atTop := by
    refine hd.inv_tendsto_nhdsGT_zero.congr fun n ↦ ?_
    change (Real.sqrt (((j n).val:ℝ)/((m n+2:ℕ):ℝ)))⁻¹ = _
    rw [Real.sqrt_div (Nat.cast_nonneg _),inv_div]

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
  exact hT.congr fun n ↦ (ringWindowMassProfileMassChordProbability_eq_map
    (show 0 < m n+2 by omega) (k n) (left n) (U n) (j n) (hj n)).symm

end NHBandPoisson
