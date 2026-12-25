module

public import CrossoverBulkMovingWindow

/-! Corollary 16.2, finite times. Uniform total variation interpolation on
bounded Borel windows, including sequences approaching the Ginibre endpoint. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

def crossoverEffectiveTime (l k : ℕ) (a : ℂ) : ℝ :=
  (l+1:ℝ)/((1+k:ℕ):ℝ)/(1-‖a‖^2)

def crossoverFiniteTimeLaw (s : ℝ) : ProbabilityMeasure PlanarVagueMeasure :=
  if hs : 0<s then crossoverCenterPointProcessLaw hs else ginibreReferenceLaw

def crossoverWindowDistance (B : Set ℂ) (P Q : ProbabilityMeasure PlanarVagueMeasure) : ℝ :=
  tvDist ((P:Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B))
    ((Q:Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B))

theorem tendsto_crossoverWindowDistance_of_common_limit
    {B : Set ℂ} {P Q : ℕ→ProbabilityMeasure PlanarVagueMeasure} {G : ProbabilityMeasure PlanarVagueMeasure}
    (hP : Tendsto (fun n ↦ crossoverWindowDistance B (P n) G) atTop (𝓝 0))
    (hQ : Tendsto (fun n ↦ crossoverWindowDistance B (Q n) G) atTop (𝓝 0)) :
    Tendsto (fun n ↦ crossoverWindowDistance B (P n) (Q n)) atTop (𝓝 0) := by
  have h := hP.add hQ
  rw [add_zero] at h
  refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ ?_) h
  unfold crossoverWindowDistance
  rw [tvDist_comm ((Q n:Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B))
    ((G:Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B))]
  exact tvDist_triangle _ _ _

theorem tendsto_crossoverBulkWindow_ginibre
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1)
    (l k : ℕ→ℕ) (hLen : ∀ᶠ n in atTop,3≤l n+1)
    (hA : Tendsto (fun n ↦ (l n+1:ℝ)/((1+k n:ℕ):ℝ)) atTop (𝓝 0))
    (a : ℕ→ℂ) (ha : ∀ n,a n∈bulk δ)
    {B : Set ℂ} (hB : MeasurableSet B) (hBound : Bornology.IsBounded B) :
    Tendsto (fun n ↦ crossoverWindowDistance B (crossoverBulkSpectralLaw (l n) (k n) (a n))
      ginibreReferenceLaw) atTop (𝓝 0) := by
  let W n := 1+k n
  let L n := l n+1
  have hErr₀ : Tendsto (fun n ↦ ginibreCorrelationErrorScale (W n) (L n)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto (0:ℝ)).comp hA
    rw [Real.sqrt_zero] at h
    refine h.congr fun n ↦ ?_
    rw [ginibreCorrelationErrorScale_eq_sqrt_ratio (by unfold W; omega : 0<W n)]
    simp only [Function.comp_apply,L,W,Nat.cast_add,Nat.cast_one]
  have hErr : Tendsto (fun n ↦ ginibreCorrelationErrorScale (W n) (L n)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hErr₀,.of_forall fun n ↦ by
      rw [mem_Ioi,ginibreCorrelationErrorScale_eq_sqrt_ratio (by unfold W; omega : 0<W n)]
      unfold L W
      positivity⟩
  have hWide : Tendsto (fun n ↦ (W n:ℝ)/ginibreUnfoldingScale (W n) (L n)) atTop atTop := by
    refine (tendsto_inv_nhdsGT_zero.comp hErr).congr ?_
    intro n
    simp only [Function.comp_apply,ginibreCorrelationErrorScale,inv_div]
  have hScale (n : ℕ) : ginibreUnfoldingScale (W n) (L n)=Real.sqrt ((l n+1:ℝ)*(1+k n:ℕ)) := by
    unfold ginibreUnfoldingScale W L
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_one,mul_comm]
  let U (p : PlanarVagueMeasure) := p.restrict B
  let P n := (crossoverBulkSpectralLaw (l n) (k n) (a n)).map U
  let Q := ginibreReferenceLaw.map U
  change Tendsto (fun n ↦ tvDist (P n:Measure PlanarVagueMeasure) (Q:Measure PlanarVagueMeasure)) atTop (𝓝 0)
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hVar := theorem1_5_ringGinibreReferenceVariation hδ hδ'
    hWide hLen hB hBound (show 0<ε/4 by positivity)
  filter_upwards [hVar] with n hn
  have hbd := tvDist_le_two_mul_of_forall_probReal_sub_le (P n) Q (ε:=ε/4) (fun E hE ↦ by
    have h := (hn (a n) (ha n) E hE).le
    rw [hScale n] at h
    exact h)
  rw [dist_zero_right,Real.norm_of_nonneg tvDist_nonneg]
  exact hbd.trans_lt (by linarith)


set_option maxHeartbeats 1500000 in
theorem tendsto_crossoverFiniteTimeInterpolation
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1)
    (l k : ℕ→ℕ) (hLen : ∀ᶠ n in atTop,3≤l n+1) (hk : Tendsto k atTop atTop)
    {τ : ℝ} (hτ : 0≤τ)
    (hA : Tendsto (fun n ↦ (l n+1:ℝ)/((1+k n:ℕ):ℝ)) atTop (𝓝 τ))
    (a : ℕ→ℂ) (ha : ∀ n,a n∈bulk δ) {a₀ : ℂ} (ha₀ : a₀∈bulk δ) (hLim : Tendsto a atTop (𝓝 a₀))
    {B : Set ℂ} (hB : MeasurableSet B) (hBound : Bornology.IsBounded B) :
    Tendsto (fun n ↦ crossoverWindowDistance B (crossoverBulkSpectralLaw (l n) (k n) (a n))
      (crossoverFiniteTimeLaw (crossoverEffectiveTime (l n) (k n) (a n)))) atTop (𝓝 0) := by
  let s n := crossoverEffectiveTime (l n) (k n) (a n)
  have hd {z : ℂ} (hz : z∈bulk δ) : 0<1-‖z‖^2 := by
    change ‖z‖^2≤1-δ at hz
    linarith
  have hs n : 0<s n := div_pos (by positivity) (hd (ha n))
  have hTime : Tendsto s atTop (𝓝 (τ/(1-‖a₀‖^2))) :=
    hA.div (tendsto_const_nhds.sub (hLim.norm.pow 2)) (hd ha₀).ne'
  have he n : crossoverFiniteTimeLaw (s n) = crossoverCenterPointProcessLaw (hs n) :=
    dite_eq_left (hs n)
  change Tendsto (fun n ↦ crossoverWindowDistance B (crossoverBulkSpectralLaw (l n) (k n) (a n))
    (crossoverFiniteTimeLaw (s n))) atTop (𝓝 0)
  simp_rw [he]
  rcases hτ.eq_or_lt with hzero | hpos
  · subst τ
    rw [zero_div] at hTime
    exact tendsto_crossoverWindowDistance_of_common_limit
      (tendsto_crossoverBulkWindow_ginibre hδ hδ' l k hLen hA a ha hB hBound)
      (Q:=fun n ↦ crossoverCenterPointProcessLaw (hs n))
      (tendsto_tvDist_crossoverCenterPointProcessLaw_ginibre s hs hTime hB hBound)
  · have ha₁ : ‖a₀‖<1 := by nlinarith [hd ha₀]
    have hW : Tendsto (fun n ↦ ((1+k n:ℕ):ℝ)) atTop atTop :=
      tendsto_natCast_atTop_iff.mpr (tendsto_atTop_mono (fun _ ↦ Nat.le_add_left _ _) hk)
    have hl' : Tendsto (fun n ↦ (l n:ℝ)+1) atTop atTop :=
      (hA.pos_mul_atTop hpos hW).congr fun n ↦ div_mul_cancel₀ _ (by positivity)
    have hl : Tendsto l atTop atTop := by
      apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
      exact (tendsto_atTop_add_const_right atTop (-1) hl').congr fun n ↦ by ring
    have hP := (critical_crossover_throughout_bulk hpos l k hl hk hA a a₀ ha₁ hLim).2.2 hB hBound
    have hQ := tendsto_tvDist_crossoverCenterPointProcessLaw_aspect s hs
      (div_pos hpos (hd ha₀)) hTime hB hBound
    exact tendsto_crossoverWindowDistance_of_common_limit (G:=crossoverCenterPointProcessLaw
      (div_pos hpos (hd ha₀))) hP hQ

set_option maxHeartbeats 1500000 in
/-- Uniform interpolation on the entire finite-time region of Corollary
16.2. The number of blocks need not diverge on the Ginibre side. -/
theorem eventually_uniform_crossoverFiniteTimeInterpolation
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1)
    (l k : ℕ→ℕ) (hLen : ∀ᶠ n in atTop,3≤l n+1) (hk : Tendsto k atTop atTop)
    {B : Set ℂ} (hB : MeasurableSet B) (hBound : Bornology.IsBounded B)
    (S : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,∀ a∈bulk δ,crossoverEffectiveTime (l n) (k n) a≤S →
      crossoverWindowDistance B (crossoverBulkSpectralLaw (l n) (k n) a)
        (crossoverFiniteTimeLaw (crossoverEffectiveTime (l n) (k n) a))<ε := by
  classical
  by_contra hNo
  obtain ⟨φ,hφ,hh⟩ := exists_seq_forall_of_frequently (not_eventually.mp hNo)
  push Not at hh
  choose a ha hs hBad using hh
  let r (n : ℕ) := (l (φ n)+1:ℝ)/((1+k (φ n):ℕ):ℝ)
  have hr n : r n∈Icc (0:ℝ) S := by
    have hd : 0<1-‖a n‖^2 := by
      have ha' : ‖a n‖^2≤1-δ := ha n
      linarith
    have hp : 0≤r n := by unfold r; positivity
    refine ⟨hp,le_trans ?_ (hs n)⟩
    change r n≤r n/(1-‖a n‖^2)
    exact (le_div_iff₀ hd).mpr (mul_le_of_le_one_right hp (sub_le_self _ (sq_nonneg _)))
  obtain ⟨x,hx,ψ,hψ,hxLim⟩ := ((isCompact_bulk δ).prod (isCompact_Icc (a:=(0:ℝ)) (b:=S))).tendsto_subseq
    (x:=fun n ↦ (a n,r n)) (fun n ↦ ⟨ha n,hr n⟩)
  have ht := hφ.comp hψ.tendsto_atTop
  have h := tendsto_crossoverFiniteTimeInterpolation hδ hδ' (l ∘ φ ∘ ψ) (k ∘ φ ∘ ψ)
    (ht.eventually hLen) (hk.comp ht) hx.2.1 ((continuous_snd.tendsto x).comp hxLim) (a ∘ ψ) (fun n ↦ ha (ψ n)) hx.1
    ((continuous_fst.tendsto x).comp hxLim) hB hBound
  obtain ⟨n,hn⟩ := (h.eventually_lt_const hε).exists
  exact (not_lt_of_ge (hBad (ψ n))) hn

end NHBandPoisson
