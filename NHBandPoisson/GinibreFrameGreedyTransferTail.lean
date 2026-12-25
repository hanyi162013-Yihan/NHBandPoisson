module

public import NHBandPoisson.GinibreGreedyIntervals
public import NHBandPoisson.GinibreGaussianCountMoment
public import NHBandPoisson.GinibreFrameTrueTransferTail

/-! Every completed interval contributes a threshold crossing to the
disjoint transfer maximum. This gives the count tail on the true chart. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {k n : ℕ}
local notation "U" => (GinibreHermitianComponent (k+1) → RingIncrements (n+1))

def ginibreFrameTangentIntervalTransferLog (x : U) (s : GinibreLineInterval (n+1)) : ℝ :=
  ginibreFrameClosedIntervalTransferLog (ginibreFrameQuadraticReadout x) s

def ginibreFrameTangentGreedyIntervalCount (τ : ℝ) (x : U) : ℕ :=
  ginibreGreedyIntervalCount (ginibreFrameTangentIntervalTransferLog x) τ

theorem measurable_ginibreFrameTangentGreedyIntervalCount (τ : ℝ) :
    Measurable (ginibreFrameTangentGreedyIntervalCount (k:=k) (n:=n) τ) := by
  apply measurable_ginibreGreedyIntervalCount
  intro s
  exact (measurable_ginibreFrameClosedIntervalTransferLog s).comp measurable_ginibreFrameQuadraticReadout

theorem ginibreFrameTangentGreedyIntervalCount_gt_imp_transfer (τ : ℝ) (j : ℕ) (x : U)
    (hj : j<ginibreFrameTangentGreedyIntervalCount τ x) :
    (j:ℝ)*τ≤ginibreFrameTangentDisjointTransferLog j x :=
  ginibreGreedyIntervalCount_gt_imp_logMaximum (ginibreFrameTangentIntervalTransferLog x) τ j hj

theorem exists_ginibreFrameTangentGreedyIntervalCount_tail
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) :
    ∃ (W₀ : ℕ) (ε₀ η τ B : ℝ) (C : ℝ≥0∞),
      0<ε₀ ∧ 0<η ∧ 0<τ ∧ 0<B ∧ C≠⊤ ∧
      ∀ {n W : ℕ}, 3≤n+1 → W₀≤W → 0<W →
        ∀ {q ε : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ → (n+1:ℝ)/W≤η →
          ∀ (j : ℕ),
            let h := (n+1:ℝ)/W
            ((ginibreFrameNormalizedTrueTangentMeasure k n W q).restrict
                (ginibreFrameClippingBox (k:=k) (n:=n) ε))
              {x | j<ginibreFrameTangentGreedyIntervalCount τ x}≤
                C*ENNReal.ofReal (Real.exp (-((j:ℝ)^2/(B*h)))) := by
  obtain ⟨W₀,ε₀,η,C,A,B,hε,hη,hC,hA,hB,hTail⟩ := exists_ginibreFrameTrueTransfer_tail hδ hδ' k
  refine ⟨W₀,ε₀,min η 1,A+1,B,C,hε,lt_min hη zero_lt_one,by positivity,hB,hC,?_⟩
  intro n W hL hW₀ hW q ε hq hBulk hε₀ hCut hh j h
  have hSqrt : Real.sqrt h≤1 :=
    (Real.sqrt_le_sqrt (hh.trans (min_le_right _ _))).trans_eq Real.sqrt_one
  have hSub : {x | j<ginibreFrameTangentGreedyIntervalCount (A+1) x}⊆
      {x | A*j*Real.sqrt h+(j:ℝ)≤ginibreFrameTangentDisjointTransferLog (k:=k) (n:=n) j x} := by
    intro x hx
    have ht := ginibreFrameTangentGreedyIntervalCount_gt_imp_transfer (A+1) j x hx
    refine le_trans ?_ ht
    have h := mul_le_mul_of_nonneg_left hSqrt (mul_nonneg hA.le (Nat.cast_nonneg j))
    linarith only [h]
  exact (measure_mono hSub).trans
    (hTail hL hW₀ hW hq hBulk hε₀ hCut (hh.trans (min_le_left _ _)) j (Nat.cast_nonneg j))

theorem exists_lintegral_exp_sq_ginibreFrameTangentGreedyIntervalCount_le
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) {p : ℝ} (hp : 0≤p) :
    ∃ (W₀ : ℕ) (ε₀ η τ : ℝ) (C : ℝ≥0∞),
      0<ε₀ ∧ 0<η ∧ 0<τ ∧ C≠⊤ ∧
      ∀ {n W : ℕ}, 3≤n+1 → W₀≤W → 0<W →
        ∀ {q ε : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ → (n+1:ℝ)/W≤η →
          (∫⁻ x in ginibreFrameClippingBox (k:=k) (n:=n) ε,
            ENNReal.ofReal (Real.exp (p*(ginibreFrameTangentGreedyIntervalCount τ x:ℝ)^2))
              ∂ginibreFrameNormalizedTrueTangentMeasure k n W q)≤C := by
  obtain ⟨W₁,ε₀,η,τ,B,C,hε,hη,hτ,hB,hC,hTail⟩ := exists_ginibreFrameTangentGreedyIntervalCount_tail hδ hδ' k
  obtain ⟨W₂,b,hb,hMass⟩ := exists_ginibreFrameTrueTangentMeasure_univ_bounds hδ hδ' k
  obtain ⟨D,hD,hMom⟩ := exists_lintegral_exp_sq_count_le hp hC
  let c := 1/(B*(2*p+1))
  have hc : 0<c := by unfold c; positivity
  refine ⟨max W₁ W₂,ε₀,min (min η b) c,τ,D,hε,lt_min (lt_min hη hb) hc,hτ,hD,?_⟩
  intro n W hL hW₀ hW q ε hq hBulk hε₀ hCut hh
  let h := (n+1:ℝ)/W
  let S := ginibreFrameClippingBox (k:=k) (n:=n) ε
  let μ := ginibreFrameNormalizedTrueTangentMeasure k n W q
  have hW' : 0<(W:ℝ) := by exact_mod_cast hW
  have hBh : 0<B*h := by unfold h; positivity
  have h' : h≤min η b := hh.trans (min_le_left _ _)
  obtain ⟨hLo,hTop⟩ := hMass hL ((le_max_right _ _).trans hW₀) hW
    (h'.trans (min_le_right _ _)) hq hBulk
  have h₀ : ginibreFrameTrueTangentMeasure k n W q Set.univ≠0 :=
    ne_of_gt ((ENNReal.inv_pos.mpr (by simp : (2:ℝ≥0∞)≠⊤)).trans_le hLo)
  let : IsProbabilityMeasure μ := isProbabilityMeasure_ginibreFrameNormalizedTrueTangentMeasure h₀ hTop
  have hμ : (μ.restrict S) Set.univ≤1 :=
    (Measure.restrict_le_self (s:=S) (μ:=μ) Set.univ).trans_eq measure_univ
  have ha : 2*p+1≤1/(B*h) := by
    apply (le_div_iff₀ hBh).mpr
    have hx := (le_div_iff₀ (show 0<B*(2*p+1) by positivity)).mp (hh.trans (min_le_right _ _))
    linarith only [hx,show (2*p+1)*(B*h)=h*(B*(2*p+1)) by ring]
  apply hMom (μ.restrict S) hμ _ (measurable_ginibreFrameTangentGreedyIntervalCount τ) ha
  intro j
  refine (hTail hL ((le_max_left _ _).trans hW₀) hW hq hBulk hε₀ hCut
    (h'.trans (min_le_left _ _)) j).trans_eq ?_
  congr 3
  ring

end NHBandPoisson
