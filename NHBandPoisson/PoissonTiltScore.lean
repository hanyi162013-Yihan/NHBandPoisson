module

public import NHBandPoisson.PoissonTiltLog

/-! For a fixed omitted share and either Jacobian branch, the
coordinate score estimate on the tilted Gibbs law leaves at least
half the mass inside the prescribed good set. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

def probeScoreLevel (W n : ℕ) : ℝ :=
  22/(W:ℝ) + Real.sqrt (44*Real.log (8*(n:ℝ))/W)

def ProbeScoreSmall (W : ℕ) (r : Fin (n+1)) (q u : ℝ) (y : Fin n → ℝ) : Prop :=
  ∀ i, |openPathEdgeScore (growingDensityPinEnergyCoefficient r q u) y i| ≤ probeScoreLevel W n

private theorem probeTiltMass_half {F : (Fin n → ℝ) → ℝ≥0∞} {G : Set (Fin n → ℝ)}
    (hG : MeasurableSet G) (hfin : (∫⁻ y,F y) ≠ ∞)
    (h : (∫⁻ y in Gᶜ,F y) ≤ ENNReal.ofReal (1/2) * ∫⁻ y,F y) :
    (∫⁻ y,F y) ≤ 2 * ∫⁻ y in G,F y := by
  let a := ENNReal.ofReal (1/2)
  let Z := ∫⁻ y,F y
  have h2 : a+a=1 := by
    unfold a
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have he : a*Z+a*Z=Z := by rw [← add_mul,h2,one_mul]
  have hl : a*Z ≤ ∫⁻ y in G,F y := by
    apply ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
    rw [he]
    exact (lintegral_add_compl F hG).symm.le.trans (add_le_add le_rfl h)
  rw [two_mul]
  exact he.symm.le.trans (add_le_add hl hl)

theorem probeScore_tail_constant (hn : 0<n) :
    (n:ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-Real.log (8*(n:ℝ)))) ≤ ENNReal.ofReal (1/2) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  rw [Real.exp_neg,Real.exp_log (by positivity),← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((show (n:ℝ) * (2 * (8*(n:ℝ))⁻¹) = 1/4 by field_simp; norm_num).le.trans
    (by norm_num : (1:ℝ)/4 ≤ 1/2))

theorem probeTiltLog_good (hW : 45≤W) (hn : 0<n) (r j : Fin (n+1)) (b : Bool)
    {δ q p u : ℝ} (hδ : 0<δ) (hq : q ∈ Icc 0 (1-δ)) (hw : 12≤δ*(W:ℝ))
    (hp : |p|≤1) (hu : u ∈ Icc (0:ℝ) 1)
    {G : Set (Fin n → ℝ)} (hG : MeasurableSet G) (hg : ∀ y,ProbeScoreSmall W r q u y → y ∈ G) :
    let F := openPathGibbsWeight (growingDensityPinEnergyCoefficient r q u) W
      (probeTiltLog W r j b q p)
    (∫⁻ y,F y) ≤ 2 * ∫⁻ y in G,F y := by
  intro F
  have h₂ : 2≤W := by omega
  have hQ (i) := growingDensityPinEnergyCoefficient_mem_Icc r i hq hu
  have hlog : 0 ≤ Real.log (8*(n:ℝ)) :=
    Real.log_nonneg (by linarith [show (1:ℝ) ≤ n by exact_mod_cast hn])
  have ht := openPathGibbs_anyTail_le (fun i ↦ (hQ i).1) (fun i ↦ (hQ i).2.trans (by linarith))
    (show 0<(W:ℝ) by positivity) volume (measurable_probeTiltLog h₂ r j b hδ hq hw p)
    (probeTiltLog_coordinate h₂ r j b hδ hq hw hp) hlog
  refine probeTiltMass_half hG (probeTiltLog_finite hW r j b hδ hq hw hp hu)
    ((lintegral_mono_set ?_).trans (ht.trans (mul_le_mul_left (probeScore_tail_constant hn) _)))
  intro y hy
  by_contra h
  exact hy (hg y (fun i ↦ le_of_not_gt (fun hi ↦ h ⟨i,hi⟩)))

end NHBandPoisson

