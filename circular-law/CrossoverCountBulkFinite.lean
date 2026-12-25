module

public import CrossoverCountBulkMean

/-! Corollary 16.2 on bounded time intervals. Both count laws move.
First moments converge by the one-point formulas and the count atoms
converge by total variation on the union of the windows. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

variable {I : Type} [Fintype I]
local notation "V" => I → ℕ

/-- A coupling criterion for the Wasserstein comparison in Corollary 16.2. -/
def CrossoverCountApprox (B : I→Set ℂ) (hB : ∀ i,MeasurableSet (B i))
    (l k : ℕ) (a : ℂ) (ε : ℝ) : Prop :=
  ∃ Γ : Measure (V×V),
    Γ.map Prod.fst=(crossoverCountReadoutLaw (crossoverBulkSpectralLaw l k a) B hB:Measure V) ∧
    Γ.map Prod.snd=(crossoverCountReadoutLaw
      (crossoverFiniteTimeLaw (crossoverEffectiveTime l k a)) B hB:Measure V) ∧
    (∫⁻ p,crossoverCountTransportCost p ∂Γ)<ENNReal.ofReal ε

theorem crossoverEffectiveTime_pos_of_bulk {δ : ℝ} (hδ : 0<δ) {a : ℂ} (ha : a∈bulk δ) (l k : ℕ) :
    0<crossoverEffectiveTime l k a := by
  change ‖a‖^2≤1-δ at ha
  exact div_pos (by positivity) (by linarith)

set_option maxHeartbeats 1800000 in
theorem eventually_crossoverCountApprox_finite_limit
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1)
    (l k : ℕ→ℕ) (hLen : ∀ᶠ n in atTop,3≤l n+1) (hk : Tendsto k atTop atTop)
    {τ : ℝ} (hτ : 0≤τ)
    (hA : Tendsto (fun n ↦ (l n+1:ℝ)/((1+k n:ℕ):ℝ)) atTop (𝓝 τ))
    (a : ℕ→ℂ) (ha : ∀ n,a n∈bulk δ) {a₀ : ℂ} (ha₀ : a₀∈bulk δ) (hLim : Tendsto a atTop (𝓝 a₀))
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (hb : ∀ i,Bornology.IsBounded (B i))
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,CrossoverCountApprox B hB (l n) (k n) (a n) ε := by
  let P n := crossoverBulkSpectralLaw (l n) (k n) (a n)
  let s n := crossoverEffectiveTime (l n) (k n) (a n)
  let t := τ/(1-‖a₀‖^2)
  have hd : 0<1-‖a₀‖^2 := by
    change ‖a₀‖^2≤1-δ at ha₀
    linarith
  have ht : 0≤t := div_nonneg hτ hd.le
  have hs : Tendsto s atTop (𝓝 t) :=
    hA.div (tendsto_const_nhds.sub (hLim.norm.pow 2)) hd.ne'
  let Q n := crossoverFiniteTimeLaw (s n)
  let G := crossoverFiniteTimeLaw t
  let U := ⋃ i,B i
  have hU := MeasurableSet.iUnion hB
  have hbU := Bornology.isBounded_iUnion.mpr hb
  have hQ : Tendsto (fun n ↦ crossoverWindowDistance U (Q n) G) atTop (𝓝 0) :=
    tendsto_crossoverFiniteTimeLaw_window s ht hs hU hbU
  have hPQ : Tendsto (fun n ↦ crossoverWindowDistance U (P n) (Q n)) atTop (𝓝 0) :=
    tendsto_crossoverFiniteTimeInterpolation hδ hδ' l k hLen hk hτ hA a ha ha₀ hLim hU hbU
  have hP : Tendsto (fun n ↦ crossoverWindowDistance U (P n) G) atTop (𝓝 0) := by
    have h := hPQ.add hQ
    rw [add_zero] at h
    exact squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ tvDist_triangle _ _ _) h
  let μ (p : ProbabilityMeasure PlanarVagueMeasure) := (crossoverCountReadoutLaw p B hB:Measure V)
  have hP' := tendsto_crossoverCountReadout_of_window P G hB hP
  have hQ' := tendsto_crossoverCountReadout_of_window Q G hB hQ
  have hM (u) : crossoverCountFirstMoment (μ (crossoverFiniteTimeLaw u))=
      ∑ i,ENNReal.ofReal (volume.real (B i)*Real.pi⁻¹) := crossoverCountFirstMoment_finiteTime u hB hb
  refine eventually_exists_crossoverCountCoupling_of_firstMoments (fun n ↦ μ (P n))
    (fun n ↦ μ (Q n)) (μ G) ?_
    (fun _ ↦ ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hP' (by simp))
    (fun _ ↦ ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hQ' (by simp))
    ?_ ?_ hε
  · rw [hM t]
    exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top
  · rw [hM t]
    have hD := fun R hR ↦ tendsto_crossoverBulkOnePoint_finiteTime hδ hδ' l k hLen hk hτ hA
      a ha ha₀ hLim (R:=R) hR
    unfold μ P crossoverBulkSpectralLaw
    simp_rw [crossoverCountFirstMoment_scaledBand]
    exact tendsto_finsetSum _ fun i _ ↦ tendsto_crossoverBulkCountMean_of_onePoint l k a hD (hB i) (hb i)
  · unfold Q G
    simp_rw [hM]
    exact tendsto_const_nhds

set_option maxHeartbeats 1300000 in
theorem eventually_uniform_crossoverCountApprox_bounded
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1)
    (l k : ℕ→ℕ) (hLen : ∀ᶠ n in atTop,3≤l n+1) (hk : Tendsto k atTop atTop)
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (hb : ∀ i,Bornology.IsBounded (B i))
    (S : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,∀ a∈bulk δ,(l n+1:ℝ)/((1+k n:ℕ):ℝ)≤S →
      CrossoverCountApprox B hB (l n) (k n) a ε := by
  classical
  by_contra hNo
  obtain ⟨φ,hφ,hh⟩ := exists_seq_forall_of_frequently (not_eventually.mp hNo)
  push Not at hh
  choose a ha hs hBad using hh
  let r (n : ℕ) := (l (φ n)+1:ℝ)/((1+k (φ n):ℕ):ℝ)
  have hr n : r n∈Icc (0:ℝ) S := ⟨by unfold r; positivity,hs n⟩
  obtain ⟨x,hx,ψ,hψ,hxLim⟩ := ((isCompact_bulk δ).prod (isCompact_Icc (a:=(0:ℝ)) (b:=S))).tendsto_subseq
    (x:=fun n ↦ (a n,r n)) (fun n ↦ ⟨ha n,hr n⟩)
  have ht := hφ.comp hψ.tendsto_atTop
  have h := eventually_crossoverCountApprox_finite_limit hδ hδ' (l ∘ φ ∘ ψ) (k ∘ φ ∘ ψ)
    (ht.eventually hLen) (hk.comp ht) hx.2.1 ((continuous_snd.tendsto x).comp hxLim) (a ∘ ψ)
    (fun n ↦ ha (ψ n)) hx.1 ((continuous_fst.tendsto x).comp hxLim) hB hb hε
  obtain ⟨n,hn⟩ := h.exists
  exact hBad (ψ n) hn

end NHBandPoisson
