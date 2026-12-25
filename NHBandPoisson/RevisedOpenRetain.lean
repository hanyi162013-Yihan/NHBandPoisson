module

public import NHBandPoisson.RevisedOpenDiscard

/-! The good set depends only on the three neighbor shares and the
number of forced slots at each vertex. It is independent of the final
choice of active interval and measurable in the common measure. -/

@[expose] public noncomputable section

open MeasureTheory Filter Metric
open NHBandPoisson.RevisedRing
open scoped ENNReal Topology

namespace NHBandPoisson.RevisedOpen

variable {W n L k : ℕ} {δ θ T r : ℝ} {z : ℂ}

def retained (W n : ℕ) (θ T : ℝ) : Set (Position n) :=
  {ω | ∀ i : Fin (n+1),
    |(raw W ω).p i-1/3| ≤ envelope (columnEta W) θ T i ∧
    |(raw W ω).s i-1/3| ≤ envelope (columnEta W) θ T i ∧
    |(raw W ω).x i-1/3| ≤ envelope (columnEta W) θ T i ∧
    |(raw W ω).t i-(1-(raw W ω).q)| ≤ envelope (columnEta W) θ T i}

theorem measurableSet_retained : MeasurableSet (retained W n θ T) := by
  unfold retained
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  have hm (j : Fin 3) : MeasurableSet {ω : Position n |
      |openPathMaskedShare (openPathMassLogIncrements ω.2.1) i j - 1/3| ≤
        envelope (columnEta W) θ T i} :=
    measurableSet_le (continuous_abs.measurable.comp ((measurable_share i j).sub_const (1/3))) measurable_const
  have ha : Measurable (fun ω : Position n ↦ (raw W ω).a i) :=
    (measurable_pi_apply i).comp (measurable_sample_a (M:=0) (W:=W) (R:=fun _ ↦ 0))
  have ht : Measurable (fun ω : Position n ↦ (raw W ω).t i) :=
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp ha).div_const (W:ℝ)
  have hfin : MeasurableSet {ω : Position n | |(raw W ω).t i-(1-(raw W ω).q)| ≤
      envelope (columnEta W) θ T i} := by
    apply measurableSet_le _ measurable_const
    exact continuous_abs.measurable.comp (ht.sub (measurable_const.sub (measurable_fst.norm.pow_const 2)))
  exact (hm 0).inter ((hm 2).inter ((hm 1).inter hfin))

theorem retained_typical (h : Large W (δ/4) T (columnEta W)) (hθ : 0<θ) (hθ' : θ<1)
    (hT : 0≤T) (hL : (T+10)*θ^L ≤ δ/96) {ω : Position n} (hω : ω∈retained W n θ T) :
    Typical (sample W (windowWidth (columnEta W)) (threshold W θ T) ω)
      (active (n+1) L) δ (slack W θ T) := by
  intro i hi
  obtain ⟨hp,hs,hx,ht⟩ := hω i
  have he : envelope (columnEta W) θ T i ≤ slack W θ T i := by
    have := h.pos
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤10))
      (by positivity)
  exact ⟨slack_small h hθ hθ' hT hL i hi,hp.trans he,hs.trans he,hx.trans he,ht.trans he⟩

theorem small_disk_bulk (hδ : 0<δ) (hz : z∈bulk δ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,∀ w∈ball z r,δ/2 ≤ 1-‖w‖^2 := by
  have hh : ContinuousAt (fun w : ℂ ↦ ‖w‖^2) z := continuousAt_id.norm.pow 2
  obtain ⟨ρ,hρ,h⟩ := Metric.continuousAt_iff.mp hh (δ/2) (by positivity)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hρ)] with r hr w hw
  have ht := h (lt_trans (mem_ball.mp hw) hr)
  rw [Real.dist_eq] at ht
  linarith [show ‖z‖^2 ≤ 1-δ from hz,(abs_lt.mp ht).2]

def ExactCounts (k n : ℕ) (A : Finset (Fin (n+1))) : Prop :=
  ∀ j : Insertion n,Expansion k (observable k A j) (uncut (k+1) A j)

variable {A : Finset (Fin (n+1))}

theorem ExactCounts.spectral (h : ExactCounts k n A) (hn : 0<n) (hr : 0<r) :
    Integrable (uncut (k+1) A none) (countMeasure k n z r) ∧
    (∫ ω,uncut (k+1) A none ω ∂countMeasure k n z r)=pathColumnMean (k+1) A z r := by
  rw [pathColumnMean_gaussian hn]
  refine (h none).integral (measurable_uncut _) (uncut_nonneg _) hr ?_
  change gaussianDisk k n z r (spectralFunction k A)≠⊤
  rw [← pathColumnDisk_gaussian hn]
  exact pathColumnDisk_ne_top (Nat.succ_pos _) _ _ hr

theorem ExactCounts.mark (h : ExactCounts k n A) (hn : 0<n) (hr : 0<r) (b : Fin (n+1)) :
    Integrable (uncut (k+1) A (some b)) (countMeasure k n z r) ∧
    (∫ ω,uncut (k+1) A (some b) ω ∂countMeasure k n z r)=
      blockMean (Nat.succ_pos k) (Nat.succ_pos n) b z r := by
  rw [blockMean_gaussian hn]
  refine (h (some b)).integral (measurable_uncut _) (uncut_nonneg _) hr ?_
  change gaussianDisk k n z r (markedFunction k b)≠⊤
  rw [← blockDisk_gaussian hn]
  exact blockDisk_ne_top _ _ _ _ _

end NHBandPoisson.RevisedOpen
