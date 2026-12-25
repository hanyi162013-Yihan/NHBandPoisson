module

public import NHBandPoisson.RevisedOpenRetain

/-! Explicit reduction of the open comparison to a finite polynomial
identity at each profile and upper bounds on nonnegative discarded
mass. The measure, support, smoothing widths, caps and disk limit are
all fixed here. -/

@[expose] public noncomputable section

open MeasureTheory Filter Metric Finset
open NHBandPoisson.RevisedRing
open scoped ENNReal Topology

namespace NHBandPoisson.RevisedOpen

variable {k n L : ℕ} {δ θ T H r : ℝ} {z : ℂ}

def loss (k n : ℕ) (A : Finset (Fin (n+1))) (θ T : ℝ) (z : ℂ) (r : ℝ) (j : Insertion n) :=
  ∫ ω, discarded (k+1) A (threshold (k+1) θ T) j (retained (k+1) n θ T) ω
    ∂countMeasure k n z r

def TailBounds (k n : ℕ) (A : Finset (Fin (n+1))) (θ T H : ℝ) (z : ℂ) (r : ℝ) :=
  loss k n A θ T z r none ≤ H*((k+1:ℕ):ℝ)⁻¹^5 ∧
  (∑ i,loss k n A θ T z r (some i)) ≤ H*((k+1:ℕ):ℝ)⁻¹^5

set_option maxHeartbeats 700000 in
theorem diskLaw_of_bounds
    (h : Large (k+1) (δ/4) T (columnEta (k+1))) (hδ : δ≤1)
    (hθ : 0<θ) (hθ' : θ<1) (hT : 0≤T) (hL : (T+10)*θ^L ≤ δ/96)
    (hn : 0<n) (hr : 0<r) (hb : ∀ w∈ball z r,δ≤1-‖w‖^2)
    (hc : ExactCounts k n (active (n+1) L))
    (ht : TailBounds k n (active (n+1) L) θ T H z r)
    (hm : |(∑ b,blockMean (Nat.succ_pos k) (Nat.succ_pos n) b z r) -
      (columnOpenMarked (k+1) (n+1) z).toReal| ≤ ((k+1:ℕ):ℝ)⁻¹^5) :
    Nonempty (DiskLaw (k+1) n L z r δ θ (boundaryFactor θ T L) (H+1)) := by
  let ν := countMeasure k n z r
  let S := retained (k+1) n θ T
  let A := active (n+1) L
  let M := windowWidth (columnEta (k+1))
  let R := threshold (n:=n) (k+1) θ T
  let W := k+1
  let b := blockMean (Nat.succ_pos k) (Nat.succ_pos n)
  let m (i : Fin (n+1)) := ∫ ω in S,(sample W M R ω).mark i ∂ν
  have hS : MeasurableSet S := measurableSet_retained
  have hM : 0<M := windowWidth_pos h.pos
  have hp : ∀ᵐ ω ∂ν,∀ i,0<ω.2.1 i := countMeasure_pos
  have hz : ∀ᵐ ω ∂ν,ω.1∈ball z r := countMeasure_near
  have hu (i : Fin (n+1)) := hc.mark (z:=z) hn hr i
  have hs := hc.spectral (z:=z) hn hr
  have hplus (i : Fin (n+1)) := plus_bound (M:=M) (R:=R) i hp (hu i).1 hS
  refine ⟨⟨ν.restrict S,M,R,slack W θ T,threshold_widths h hδ hθ hT A,slack_bound hθ hT L,
    slack_small h hθ hθ' hT hL,ae_restrict_of_ae hz,
    ae_restrict_of_ae (hz.mono fun _ hω ↦ hb _ hω),ae_restrict_of_ae hp,
    (ae_restrict_mem hS).mono (fun _ hω ↦ retained_typical h hθ hθ' hT hL hω),
    fun i ↦ (hplus i).1,?_,?_,?_⟩⟩
  · intro i
    have hcap := blockMean_cap (Nat.succ_pos k) (Nat.succ_pos n) i z hr
    rw [Nat.cast_succ] at hcap
    exact (hplus i).2.trans ((hu i).2.trans_le hcap)
  · rw [← hs.2]
    refine (discard_integral (R:=R) hM hp hs.1 hS).2.trans (ht.1.trans ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  · have hdiff (i : Fin (n+1)) : |m i-b i z r|≤loss k n A θ T z r (some i) := by
      rw [abs_sub_comm,show b i z r=_ from (hu i).2.symm]
      exact (discard_integral (R:=R) hM hp (hu i).1 hS).2
    refine (abs_sub_le (∑ i,m i) (∑ i,b i z r) _).trans ?_
    rw [← sum_sub_distrib,add_mul,one_mul]
    exact add_le_add ((abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ ↦ hdiff i)).trans ht.2)) hm

/-- The two finite forced-count expansions at a fixed positive profile. -/
def OpenExpansions : Prop :=
  ∀ k n : ℕ,0<k → 0<n → ∀ A : Finset (Fin (n+1)),ExactCounts k n A

/-- The cutoff input consists only of nonnegative tails of explicit
table weights. It does not involve the eigenvalue density. -/
def OpenTableTails : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∃ θ : ℝ,0<θ ∧ θ<1 ∧ ∃ T ≥ 0, ∃ H ≥ 0, ∀ L : ℕ,
    ∀ᶠ k : ℕ in atTop,∀ n : ℕ,k+1≤n+1 → n+1≤(k+1)^2 → ∀ z∈bulk δ,
      ∀ᶠ r : ℝ in 𝓝[>] 0,TailBounds k n (active (n+1) L) θ T H z r

theorem openTableLaw_of_tails (hex : OpenExpansions) (htails : OpenTableTails) :
    OpenColumnTableLaw := by
  intro δ hδ hδ'
  obtain ⟨θ,hθ,hθ',T,hT,H,hH,hB⟩ := htails δ hδ hδ'
  obtain ⟨L,hL⟩ := boundary_exists (show 0<δ/2 by positivity) hθ hθ' T
  refine ⟨L,θ,hθ,hθ',boundaryFactor θ T L,by unfold boundaryFactor; positivity,
    boundaryFactor_large hθ hT L,H+1,by positivity,?_⟩
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hB L)
  filter_upwards [large_eventually (show 0<δ/2/4 by positivity) hT,
    eventually_ge_atTop (K+1)] with W hw hW n hn hn' z hz
  cases W with
  | zero => omega
  | succ k =>
    have hk := hw.width
    have he := hex k n (by omega) (by omega) (active (n+1) L)
    filter_upwards [hK k (by omega) n hn hn' z hz,self_mem_nhdsWithin,small_disk_bulk hδ hz,
      blockMean_eventually (Nat.succ_pos k) (Nat.succ_pos n) z] with r ht hr hb hm
    exact diskLaw_of_bounds hw (by linarith) hθ hθ' hT hL (by omega) hr hb he ht hm

theorem comparison_of_tails (hex : OpenExpansions) (htails : OpenTableTails) :
    OpenActiveColumnComparison :=
  openActiveColumnComparison (openTableLaw_of_tails hex htails)

end NHBandPoisson.RevisedOpen
