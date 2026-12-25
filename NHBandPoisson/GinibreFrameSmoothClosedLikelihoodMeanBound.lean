module

public import NHBandPoisson.GinibreFrameConstantShiftMoments
public import NHBandPoisson.GinibreFrameSmoothShiftMoment

/-! The smooth closed likelihood has mean 1+O(L/W) under the actual
successively closed tangent bridge. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

set_option maxHeartbeats 4600000 in
theorem exists_ginibreFrameSmoothClosedLikelihood_mean_error_le
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) :
    ∃ ε₀ C : ℝ, 0<ε₀ ∧ 0<C ∧
      ∀ {n : ℕ}, 3≤n+1 → ∀ {q W ε : ℝ}, 0≤q → q≤1-δ → 0<W → 0<ε → ε≤ε₀ →
        (n+1:ℝ)/W≤1 →
        let μ := ginibrePositiveFrameTangentGaussian (k+1) n q W
        let Y := ginibreFrameSmoothClosedLikelihood (k:=k) (n:=n) ε q W
        Integrable Y μ ∧ |(∫ x, Y x ∂μ)-1|≤C*((n+1:ℝ)/W) := by
  obtain ⟨A,hA,hFourth⟩ := exists_ginibreFrameClosedTangentShiftSize_fourth_le hδ hδ' k
  obtain ⟨a,B,ha,hB,hShift⟩ := exists_ginibreFrameSmoothLikelihoodShiftLog_sq_le hδ hδ' k hA.le
  obtain ⟨b,D,hb,hD,hMean⟩ := exists_ginibreFrameSmoothLikelihood_mean_le_of_shiftLog hδ hδ' k
  obtain ⟨c,_,hc,_,hI⟩ := exists_integral_pow_ginibreFrameSmoothClosedLikelihood_le hδ hδ' k 1
  refine ⟨min a (min b c),D*(1+Real.sqrt B),lt_min ha (lt_min hb hc),by positivity,?_⟩
  intro n hn q W ε hq hq' hW hε hCut hh μ Y
  let p : GinibreFrameBulkParameters δ := ⟨n,q,W,hq,hq',hW,hh⟩
  have h := hFourth p
  have hR := hShift hq hq' hW hε (hCut.trans (min_le_left _ _)) n h.1 h.2
  have hM := hMean hn hq hq' hW hε (hCut.trans ((min_le_right _ _).trans (min_le_left _ _))) hh hR.1
  have hII := hI hn hq hq' hW hε (hCut.trans ((min_le_right _ _).trans (min_le_right _ _))) hh
  have hIntegrable : Integrable Y μ := by simpa only [pow_one] using hII.1
  let t := (n+1:ℝ)/W
  have hT : 0≤t := div_nonneg (by positivity) hW.le
  have hBound : Real.sqrt (B*t^2)=Real.sqrt B*t := by
    rw [Real.sqrt_mul hB.le,Real.sqrt_sq hT]
  refine ⟨hIntegrable,hM.trans ?_⟩
  change D*(t+Real.sqrt (∫ x, ginibreFrameSmoothLikelihoodShiftLog ε q W x ^ 2 ∂μ))≤_
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.sqrt_le_sqrt hR.2)) hD.le).trans_eq ?_
  rw [hBound]
  ring

end NHBandPoisson
