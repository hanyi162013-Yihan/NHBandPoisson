module

public import NHBandPoisson.PoissonSegmentEnergy

/-! The potential slope in Section 4.1, Step 3, follows from (4.5)
and the telescoping expansion with the exact displacement p/(Wα). -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

def ProbePotentialSlope (r j : Fin (n+1)) (w q p C : ℝ) (y : Fin n → ℝ) : Prop :=
  let x := probeRatioShift r j w q p
  let d := (openBlockDistance r j:ℝ)
  let τ := d / probeRatioScale w q
  ∀ t ∈ Icc (0:ℝ) 1,
    |w * (∑ i, x i * openPathEdgeScore (fun _ ↦ q) (y + t • x) i) -
      p*(probeLogRatio r j y + p*τ*t)| ≤ C + C * probeRatioRemainder w * (d/w)

theorem probeEnergy_identity (r j : Fin (n+1)) (y : Fin n → ℝ) {w q : ℝ}
    (hw : 0<w) (hq : q<1) (p t : ℝ) :
    let x := probeRatioShift r j w q p
    let Y := y + t • x
    let α := 2*(1-q)/3
    w * (∑ i,x i * openPathEdgeScore (fun _ ↦ q) Y i) -
        p*(probeLogRatio r j y + p*((openBlockDistance r j:ℝ)/probeRatioScale w q)*t) =
      (p/α) * ((∑ i,probeRatioDirection r j i * openPathEdgeScore (fun _ ↦ q) Y i) -
        α * probeLogRatio r j Y) := by
  intro x Y α
  have he : probeLogRatio r j Y =
      probeLogRatio r j y + p*((openBlockDistance r j:ℝ)/probeRatioScale w q)*t :=
    probeLogRatio_shift _ _ _ _ _ _ _
  have ha : 0 < α := by unfold α; positivity
  have hx (i : Fin n) : x i = p/(w*α)*probeRatioDirection r j i := rfl
  rw [← he]
  simp_rw [hx,mul_assoc (p/(w*α)),← Finset.mul_sum]
  field_simp

theorem probePotentialSlope_of_score (hw : 2≤W) (hn : 0<n) (hn' : n+1≤W^2)
    (he : openPathLogCubeCutoff W = Real.sqrt (144*Real.log W))
    (hg : 24 * probeIncrementScale W ≤ 1/4)
    {δ q p u C : ℝ} (hδ : 0<δ) (hq : q ∈ Icc 0 (1-δ)) (hp : |p|≤1)
    (hu : u ∈ Icc (0:ℝ) 1) (hg' : 24002/δ * probeIncrementScale W ≤ 1)
    (hC : (2/δ) * (probeEnergyBase δ + probeEnergyCube δ) ≤ C)
    (r j : Fin (n+1)) {y : Fin n → ℝ} (hy : ProbeScoreSmall W r q u y) :
    ProbePotentialSlope r j W q p C y := by
  have hw' : 0 < (W:ℝ) := by positivity
  have hq' : q<1 := by linarith [hq.2]
  have ha : 0 < 2*(1-q)/3 := by linarith
  have hb : |p/(2*(1-q)/3)| ≤ 2/δ := by
    rw [abs_div,abs_of_pos ha,div_le_div_iff₀ ha hδ]
    linarith [mul_le_mul_of_nonneg_right hp hδ.le,hq.2]
  have h₁ : 1≤(W:ℝ) := by exact_mod_cast (show 1≤W by omega)
  have hs : 0 ≤ probeIncrementScale W := (by positivity : (0:ℝ)≤1/W).trans
    (probeIncrementScale_lower h₁)
  let d := (openBlockDistance r j:ℝ)
  let R := probeRatioRemainder W * (d/W)
  have hR : 0 ≤ R := by
    have h' := zero_le_one.trans (one_le_openPathLogCubeCutoff h₁)
    unfold R probeRatioRemainder d
    positivity
  let g := 24002/δ * probeIncrementScale W
  have hE : 32*pathTaylorConstant (1+Real.log 20)*d*g^3 = probeEnergyCube δ * R := by
    unfold g probeEnergyCube R
    rw [mul_pow,probeIncrementScale_cube hw'.le]
    ring
  unfold ProbePotentialSlope
  dsimp only
  intro t ht
  let Y := y + t • probeRatioShift r j W q p
  have h := probeSegment_energy r j hδ (q:=q) ⟨hq.1,hq'.le⟩
    (by unfold g; positivity : 0≤g) hg' Y
    (fun hd i ↦ probeRatioSegment_envelope hw hn hn' he hg hδ hq hp hu ht r j hy hd i)
  rw [probeEnergy_identity r j y hw' hq' p t,abs_mul]
  refine (mul_le_mul hb h (abs_nonneg _) (by positivity)).trans ?_
  rw [show 32*pathTaylorConstant (1+Real.log 20)*(openBlockDistance r j:ℝ)*g^3 = _ from hE]
  have h₁' := probeEnergyBase_nonneg hδ
  have h₂' := probeEnergyCube_nonneg hδ
  have hA : 2/δ * probeEnergyBase δ ≤ C :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h₂') (by positivity)).trans hC
  have hB : 2/δ * probeEnergyCube δ ≤ C :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h₁') (by positivity)).trans hC
  rw [mul_add,← mul_assoc (2/δ),mul_assoc C]
  exact add_le_add hA (mul_le_mul_of_nonneg_right hB hR)

end NHBandPoisson

