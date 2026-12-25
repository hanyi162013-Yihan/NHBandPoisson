module

public import NHBandPoisson.GinibreFrameTrueClippingMass
public import NHBandPoisson.GinibreFrameSmoothClippingMass
public import NHBandPoisson.GinibreFrameSmoothLikelihoodAgreement
public import NHBandPoisson.GinibreFrameSmoothClosedLikelihoodMeanBound

/-! On the clipping box the true and smooth integrals agree exactly.
The two off-box bounds give a two-sided comparison of their partitions. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem exists_ginibrePositiveFramePartition_bounds
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) :
    ∃ C > (0:ℝ), ∃ t > (0:ℝ), ∀ (n W w : ℕ), 3≤n+1 → 0<W →
      k+1<w → 2*(k+1)≤w → ∀ {a q c : ℝ}, 0<a → a*(W:ℝ)≤w →
      0≤q → q≤1-δ → 0≤c → ((6*w:ℕ):ℝ)+c≤(1-q)*W →
      let h := (n+1:ℝ)/W
      h≤1 →
      let Z := ginibreFrameTangentFreePartition (k+1) n q W
      let P := ginibrePositiveFramePartition (k:=k+1) (n:=n) W q
      Z*ENNReal.ofReal (1-C*h)≤P ∧
        P≤Z*ENNReal.ofReal (1+C*h)+
          ENNReal.ofReal (ginibreFlatPositiveFrameGaussianVolume (k+1) (n+1) W*
            Real.exp (-c*t+(n:ℝ)*ginibreFrameTailRate (k+1) a)) := by
  obtain ⟨e,A,he,hA,hMean⟩ := exists_ginibreFrameSmoothClosedLikelihood_mean_error_le hδ hδ' k
  obtain ⟨d,hd,hSmoothTail⟩ := exists_integral_ginibreFrameSmoothLikelihood_offBox_le hδ hδ' k
  let ε := min e d
  have hε : 0<ε := lt_min he hd
  obtain ⟨B,hB,hOff⟩ := hSmoothTail hε (min_le_right _ _) 1
  obtain ⟨t,ht,hTrueTail⟩ := exists_lintegral_ginibreFrameTrueLikelihood_offBox_le hε hδ hδ' k
  refine ⟨A+B,add_pos hA hB,t,ht,?_⟩
  intro n W w hL hW hw hkw a q c ha haW hq hq' hc hWidth h hh Z P
  have hW' : 0<(W:ℝ) := by exact_mod_cast hW
  let μ := ginibrePositiveFrameTangentGaussian (k+1) n q W
  let p : GinibreFrameBulkParameters δ := ⟨n,q,W,hq,hq',hW',hh⟩
  let U := GinibreHermitianComponent (k+1) → RingIncrements (n+1)
  let V := ginibreFrameClippingBox (k:=k) (n:=n) ε
  let Y := ginibreFrameSmoothClosedLikelihood (k:=k) (n:=n) ε q W
  let F (x : U) := ginibreFrameClosedLikelihood W q (ginibreFrameTangentFreeCoordinates x)
  have hV : MeasurableSet V := measurableSet_ginibreFrameClippingBox _
  have hY₀ (x : U) : 0≤Y x := (ginibreFrameSmoothClosedLikelihood_pos _ _ _ x).le
  obtain ⟨hI,hM⟩ := hMean hL hq hq' hW' hε (min_le_left _ _) hh
  have hS : (∫ x in Vᶜ, Y x ∂μ)≤B*h := by
    simpa only [pow_one,p,GinibreFrameBulkParameters.tangentLaw] using hOff p hL
  have hM₀ := abs_le.mp hM
  have hVsplit := integral_add_compl hV hI
  have hLwr : 1-(A+B)*h≤∫ x in V, Y x ∂μ := by linarith [hM₀.1]
  have hUp : (∫ x in V, Y x ∂μ)≤1+(A+B)*h := by
    have hNN : 0≤∫ x in Vᶜ, Y x ∂μ := integral_nonneg hY₀
    have hH : 0≤h := div_nonneg (by positivity) hW'.le
    nlinarith only [hVsplit,hM₀.2,hNN,mul_nonneg hB.le hH]
  have hEq : (∫⁻ x in V, F x ∂μ)=ENNReal.ofReal (∫ x in V, Y x ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hI.integrableOn (ae_of_all _ hY₀)]
    apply setLIntegral_congr_fun hV
    intro x hx
    exact ginibreFrameClosedLikelihood_eq_smooth_of_box W x hx
  have hZ : P=Z*(∫⁻ x in V, F x ∂μ)+Z*(∫⁻ x in Vᶜ, F x ∂μ) := by
    rw [← mul_add,lintegral_add_compl F hV]
    exact ginibrePositiveFramePartition_eq_tangentPartition_mul_closedLikelihood W hq hδ hδ' hq' hW
  have hTail := hTrueTail n W w hW hw hkw ha haW hq hq' hc hWidth
  rw [hZ,hEq]
  constructor
  · refine le_trans ?_ le_self_add
    gcongr
  · have hMain : Z*ENNReal.ofReal (∫ x in V, Y x ∂μ)≤Z*ENNReal.ofReal (1+(A+B)*h) := by
      gcongr
    exact add_le_add hMain hTail

end NHBandPoisson
