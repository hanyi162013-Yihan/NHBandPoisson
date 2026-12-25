module

public import NHBandPoisson.PoissonDirectionRingLongMark
public import NHBandPoisson.PoissonDirectionRingCancellation
public import NHBandPoisson.RingMassRatioLower

/-! On returning from the marked count to the deleted row, the row
density supplies exp(-q/vᵢ). Fatou's lemma extends the exponential
moment estimate from almost every spectral point to all of them. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Matrix NNReal ENNReal Topology

namespace NHBandPoisson.DirectionRing

variable {W n m : ℕ}

def shareLikelihood (i : Site W n) (b : ℝ) (z : ℂ) (A : BandMatrix W n) :=
  ENNReal.ofReal (Real.exp (b*W*probeMatrixShare i z A - correction i z (pinnedRowCandidate A z i)))

def shareMass (i : Site W n) (b : ℝ) (z : ℂ) :=
  ∫⁻ A, shareLikelihood i b z A ∂matrixLaw W n

theorem measurable_shareLikelihood (i : Site W n) (b : ℝ) :
    Measurable (Function.uncurry (shareLikelihood i b)) := by
  have hv := (measurable_observation i).snd
  have hs : Measurable (fun p : ℂ × BandMatrix W n ↦ probeMatrixShare i p.1 p.2) :=
    ((hv.eval (a:=i)).norm.pow_const 2).div ((continuous_blockMass _).measurable.comp hv)
  exact (((hs.const_mul (b*W)).sub ((measurable_fst.norm.pow_const 2).div
    (((continuous_neighbor i.1).measurable.comp hv).div_const (3*(W:ℝ))))).exp).ennreal_ofReal

theorem measurable_shareLikelihood_fixed (i : Site W n) (b : ℝ) (z : ℂ) :
    Measurable (shareLikelihood i b z) :=
  (measurable_shareLikelihood i b).of_uncurry_left

theorem shareMass_zero (i : Site W n) (z : ℂ) : shareMass i 0 z ≤ 1 := by
  refine le_trans (b:=∫⁻ _A, (1:ℝ≥0∞) ∂matrixLaw W n) (lintegral_mono fun A ↦ ?_) (by simp)
  apply ENNReal.ofReal_le_one.mpr
  rw [Real.exp_le_one_iff,zero_mul,zero_mul,zero_sub,neg_nonpos]
  unfold correction neighborhoodMass blockMass
  positivity

private theorem share_point (hW : 0 < W) (hn : 4 ≤ n) (i : Site W n) (b : ℝ) (z : ℂ)
    (f : ℂ → ℝ≥0∞) (A : BandMatrix W n) (ξ : BoxRowColumns (support W n) i → ℂ) :
    boxPinnedMarkedIntegrand (support W n) i z (shareTest i b f) A ξ =
      ENNReal.ofReal Real.pi⁻¹ * (shareLikelihood i b z A * f z) := by
  let e := Function.Embedding.subtype (fun j ↦ support W n (i,j))
  let v := pinnedRowCandidate A z i
  have hv : gaussianRowSpectralVariance ((6*(W:ℝ≥0))⁻¹) A z i e =
      neighborhoodMass v i.1 / (3*(W:ℝ)) := by
    rw [gaussianRowSpectralVariance_eq_rowNorm_sq hW,gaussianRowNorm_sq]
    exact congrArg (· / (3*(W:ℝ))) (rowSupportMass_eq_neighborhoodMass hW (by omega) i v)
  unfold boxPinnedMarkedIntegrand shareTest probeMatrixShare shareLikelihood
  dsimp only
  rw [pinnedRowCandidate_gaussianPinnedBoxMatrix,hv,neg_div,← mul_assoc,← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [div_mul_eq_mul_div,← Real.exp_add,div_eq_inv_mul]
  simp only [v,probeMatrixShare,correction,sub_eq_add_neg,add_comm]

theorem share_density_eq (hW : 0 < W) (hn : 4 ≤ n) (i : Site W n) (b : ℝ) (z : ℂ)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    boxRowMarkedDensity (support W n) i (shareTest i b f) z =
      ENNReal.ofReal Real.pi⁻¹ * (shareMass i b z * f z) := by
  let P := support W n
  let μ := matrixLaw W n
  let ν := Measure.pi (fun _ : BoxRowColumns P i ↦ entryLaw W)
  let G (p : BandMatrix W n × (BoxRowColumns P i → ℂ)) :=
    boxPinnedMarkedIntegrand P i z (shareTest i b f) p.1 p.2
  have hG : Measurable G := measurable_boxPinnedMarkedIntegrand P i z (measurable_shareTest i b hf)
  refine (boxRowMarkedDensity_eq_lintegral_pinnedBox P i z μ
    (matrixLaw_eq_map_splitBoxRow W n i) (measurable_shareTest i b hf)).trans ?_
  change (∫⁻ p,G p ∂μ.prod ν) = _
  rw [lintegral_prod _ hG.aemeasurable]
  have he (A) : (∫⁻ ξ,G (A,ξ) ∂ν) =
      ENNReal.ofReal Real.pi⁻¹ * (shareLikelihood i b z A * f z) := by
    refine (lintegral_congr fun ξ ↦ share_point hW hn i b z f A ξ).trans ?_
    rw [lintegral_const,measure_univ,mul_one]
  have hm : Measurable (shareLikelihood i b z) :=
    measurable_shareLikelihood_fixed i b _
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_mul_const _ hm]
  rfl

theorem ae_shareMass_le (hn : 4 ≤ n) (i : Site (m+2) n) {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 < c) (hGap : c*((m+2:ℕ):ℝ) ≤ (m:ℝ)-b*((m+2:ℕ):ℝ)) :
    ∀ᵐ z : ℂ ∂volume, shareMass i b z ≤ ENNReal.ofReal (2/c^2) := by
  have hW : 0 < m+2 := by omega
  have hm : Measurable (shareMass i b) := (measurable_shareLikelihood i b).lintegral_prod_right'
  change shareMass i b ≤ᵐ[volume] (fun _ ↦ ENNReal.ofReal (2/c^2))
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hm
  intro S hS _
  let f := S.indicator (fun _ ↦ (1:ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hS
  have h := share_density_test hn i hf hb hc hGap
  simp_rw [share_density_eq hW hn i _ _ hf] at h
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    mul_left_comm (ENNReal.ofReal (2/c^2))] at h
  have hπ : ENNReal.ofReal Real.pi⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have he := (ENNReal.mul_le_mul_iff_right hπ ENNReal.ofReal_ne_top).mp h
  have hI (t : ℝ) : (∫⁻ z, shareMass i t z * f z) = ∫⁻ z in S, shareMass i t z := by
    simp only [f,← Set.indicator_mul_right,mul_one,lintegral_indicator hS]
  rw [hI,hI] at he
  refine he.trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun z ↦ mul_le_of_le_one_right bot_le (shareMass_zero i z)

theorem shareMass_le (hn : 4 ≤ n) (i : Site (m+2) n) {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 < c) (hGap : c*((m+2:ℕ):ℝ) ≤ (m:ℝ)-b*((m+2:ℕ):ℝ)) (z : ℂ) :
    shareMass i b z ≤ ENNReal.ofReal (2/c^2) := by
  have h := ae_shareMass_le hn i hb hc hGap
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp ((Measure.dense_of_ae h) z)
  have hg (j) : Measurable (shareLikelihood i b (x j)) :=
    measurable_shareLikelihood_fixed i b _
  have hlim : ∀ᶠ j : ℕ in atTop, shareMass i b (x j) ≤ ENNReal.ofReal (2/c^2) := Eventually.of_forall hx
  refine le_trans ?_ ((lintegral_liminf_le (μ:=matrixLaw (m+2) n)
    (f:=fun j ↦ shareLikelihood i b (x j)) hg).trans (liminf_le_of_frequently_le' hlim.frequently))
  apply lintegral_mono_ae
  filter_upwards [ae_ringShiftedPrincipalMinor_ne_zero (by omega) z i] with A hA
  have hv : ContinuousAt (fun w ↦ pinnedRowCandidate A w i) z :=
    continuousAt_pi.mpr fun j ↦ (analyticAt_pinnedRowCandidate_coord A i j z hA).continuousAt
  have hu : ContinuousAt (fun w ↦ probeMatrixShare i w A) z :=
    (((continuous_apply i).continuousAt.comp hv).norm.pow 2).div
      ((continuous_blockMass i.1).continuousAt.comp hv) (blockMass_pinnedRowCandidate_pos A z i).ne'
  have hpos := (blockMass_pinnedRowCandidate_pos A z i).trans_le
    (blockMass_le_neighborhoodMass _ _)
  have htau : ContinuousAt (fun w ↦ correction i w (pinnedRowCandidate A w i)) z :=
    (continuousAt_id.norm.pow 2).div (((continuous_neighbor i.1).continuousAt.comp hv).div_const _)
      (ne_of_gt (div_pos hpos (by positivity)))
  have hlim : Tendsto (fun j ↦ shareLikelihood i b (x j) A) atTop (𝓝 (shareLikelihood i b z A)) :=
    ENNReal.tendsto_ofReal (Real.continuous_exp.continuousAt.tendsto.comp
      (((hu.const_mul (b*((m+2:ℕ):ℝ))).sub htau).tendsto.comp ht))
  exact hlim.liminf_eq.ge

end NHBandPoisson.DirectionRing
