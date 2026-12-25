module

public import NHBandPoisson.PoissonScoreScale
public import NHBandPoisson.PoissonSegmentScore

/-! Equation (4.5). Moving along the translating segment preserves
the logarithmic bound with geometric layers at the two ends and at
the exceptional vertex. Restriction turns these into ordinary endpoint
layers, so the earlier path estimates apply. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

def probeLayerDecay (δ : ℝ) := 14/(14+δ/1000)

theorem probeLayerDecay_bounds {δ : ℝ} (hδ : 0<δ) :
    0 ≤ probeLayerDecay δ ∧ probeLayerDecay δ < 1 := by
  unfold probeLayerDecay
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

theorem probeRatioShift_bound {δ q p t : ℝ} (hw : 1≤W)
    (hδ : 0<δ) (hq : q ∈ Icc 0 (1-δ)) (hp : |p|≤1)
    (ht : t ∈ Icc (0:ℝ) 1) (r j : Fin (n+1)) (i : Fin n) :
    |t * probeRatioShift r j W q p i| ≤ (2/δ) * probeIncrementScale W := by
  have h₁ : (1:ℝ) ≤ W := by exact_mod_cast hw
  have hw' := zero_lt_one.trans_le h₁
  obtain ⟨ha,ha',_⟩ := probeRatioScale_bounds hw' hδ hq
  rw [probeRatioShift,Pi.smul_apply,smul_eq_mul,abs_mul,abs_mul,abs_div,
    abs_of_pos ha,abs_of_nonneg ht.1]
  refine (mul_le_of_le_one_left (by positivity) ht.2).trans
    ((mul_le_of_le_one_right (by positivity) (probeRatioDirection_abs r j i)).trans ?_)
  calc
    _ ≤ 1 / (W * (2*δ/3)) := (div_le_div_of_nonneg_right hp ha.le).trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity) ha')
    _ = (3/2) * (1/δ) * (1/(W:ℝ)) := by field_simp
    _ ≤ (2/δ) * (1/(W:ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right (by norm_num) hδ.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (probeIncrementScale_lower h₁) (by positivity)

theorem probeRatioSegment_envelope (hw : 2≤W) (hn : 0<n) (hn' : n+1≤W^2)
    (he : openPathLogCubeCutoff W = Real.sqrt (144*Real.log W))
    (hg : 24 * probeIncrementScale W ≤ 1/4)
    {δ q p u t : ℝ} (hδ : 0<δ) (hq : q ∈ Icc 0 (1-δ)) (hp : |p|≤1)
    (hu : u ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (r j : Fin (n+1)) {y : Fin n → ℝ} (hy : ProbeScoreSmall W r q u y)
    {d : ℕ} (hd : d = openBlockDistance r j) (e : Fin d) :
    |(y+t • probeRatioShift r j W q p) (probeSegment r j hd e)| ≤
      24002/δ * probeIncrementScale W + Real.log 20 * probeLayerDecay δ ^ pathBondDepth e := by
  let i := probeSegment r j hd e
  have h₁ := probeScoreLevel_le hw hn hn' he
  have h₂ : 0 ≤ probeScoreLevel W n := by unfold probeScoreLevel; positivity
  have h₃ := growingDensityPin_increment_le_of_scores r y hδ hq hu h₂ (h₁.trans hg) hy i
  have h₄ := probeRatioShift_bound (by omega : 1≤W) hδ hq hp ht r j i
  have hτ := probeLayerDecay_bounds hδ
  have hl : 0 ≤ Real.log 20 := Real.log_nonneg (by norm_num)
  have hg' : 0 ≤ probeIncrementScale W := by linarith
  have hl' : 0 ≤ Real.log 20 * probeLayerDecay δ ^ pathBondDepth e :=
    mul_nonneg hl (pow_nonneg hτ.1 _)
  have hb : |y i| ≤ (1000/δ)*(24*probeIncrementScale W) +
      Real.log 20 * probeLayerDecay δ ^ pathBondDepth e := by
    refine h₃.trans (max_le ?_ ?_)
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left h₁ (by positivity)) hl'
    · exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hτ.1 hτ.2.le (probeSegment_depth r j hd e)) hl)
  exact (abs_add_le _ _).trans ((add_le_add hb h₄).trans_eq (by ring))

end NHBandPoisson

