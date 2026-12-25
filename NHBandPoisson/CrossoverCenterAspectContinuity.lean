module

public import NHBandPoisson.CrossoverCenterPointProcess
public import NHBandPoisson.RingGinibreMicroscopicLimit
public import NHBandPoisson.GinibreMicroscopicUnfoldedUnits

/-! The bounded-window laws depend continuously on the positive aspect
ratio and approach the Ginibre law as the aspect ratio tends to zero. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

def crossoverCenterPointProcessLaw {τ : ℝ} (hτ : 0<τ) : ProbabilityMeasure PlanarVagueMeasure :=
  (existsUnique_crossoverCenterPointProcess hτ).exists.choose

theorem isCrossoverCenterPointProcessLaw {τ : ℝ} (hτ : 0<τ) :
    IsCrossoverCenterPointProcess τ (crossoverCenterPointProcessLaw hτ) :=
  (existsUnique_crossoverCenterPointProcess hτ).exists.choose_spec

private theorem exists_crossoverCenterWindowDiagonal
    (τ : ℕ→ℝ) (hτ : ∀ n,0<τ n)
    {B : Set ℂ} (hB : MeasurableSet B) (hBound : Bornology.IsBounded B) :
    ∃ l k : ℕ→ℕ,Tendsto l atTop atTop ∧ Tendsto k atTop atTop ∧
      Tendsto (fun n ↦ (l n+1:ℝ)/(((1+k n:ℕ):ℝ))-τ n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ tvDist
        ((crossoverCenterSpectralLaw (l n) (k n):Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B))
        ((crossoverCenterPointProcessLaw (hτ n):Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B)))
        atTop (𝓝 0) := by
  let e (n : ℕ) := ((n:ℝ)+1)⁻¹
  have hE (n : ℕ) : 0<e n := by unfold e; positivity
  have hE₀ : Tendsto e atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  let U (p : PlanarVagueMeasure) := p.restrict B
  let Q n := (crossoverCenterPointProcessLaw (hτ n)).map U
  have hApprox (n : ℕ) : ∃ l k : ℕ,n≤l ∧ n≤k ∧ |(l+1:ℝ)/(((1+k:ℕ):ℝ))-τ n|≤e n ∧
      tvDist ((crossoverCenterSpectralLaw l k).map U:Measure PlanarVagueMeasure) (Q n:Measure PlanarVagueMeasure)≤e n := by
    obtain ⟨L,hL,hRatio⟩ := crossoverCenterCanonicalLimit_aspectSchedule 0 (hτ n)
    let l j := 1+L j
    have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun _ ↦ Nat.le_add_left _ _) hL
    have hA : Tendsto (fun j ↦ (l j+1:ℝ)/(((1+id j:ℕ):ℝ))) atTop (𝓝 (τ n)) := by
      simpa only [l,Nat.cast_add,Nat.cast_one,Nat.zero_add,id_eq] using hRatio
    have hTv := (isCrossoverCenterPointProcessLaw (hτ n) l id hl tendsto_id hA).2 hB hBound
    have hNear := (Metric.tendsto_nhds.1 hA) (e n) (hE n)
    have hClose := hTv.eventually_lt_const (hE n)
    obtain ⟨j,hj⟩ := (show ∀ᶠ j in atTop,n≤l j ∧ n≤j ∧
          |(l j+1:ℝ)/(((1+j:ℕ):ℝ))-τ n|≤e n ∧
          tvDist ((crossoverCenterSpectralLaw (l j) j).map U:Measure PlanarVagueMeasure)
            (Q n:Measure PlanarVagueMeasure)≤e n from by
      filter_upwards [hl.eventually_ge_atTop n,eventually_ge_atTop n,hNear,hClose] with j hj hj' ha hb
      exact ⟨hj,hj',by simpa only [Real.dist_eq,id_eq] using ha.le,hb.le⟩).exists
    exact ⟨l j,j,hj⟩
  choose l k hl hk hRatio hTv using hApprox
  refine ⟨l,k,tendsto_atTop_mono hl tendsto_id,tendsto_atTop_mono hk tendsto_id,?_,?_⟩
  · apply tendsto_iff_dist_tendsto_zero.2
    apply squeeze_zero (fun _ ↦ dist_nonneg) _ hE₀
    intro n
    simpa only [Real.dist_eq,sub_zero] using hRatio n
  · exact squeeze_zero (fun _ ↦ tvDist_nonneg) hTv hE₀

theorem tendsto_tvDist_crossoverCenterPointProcessLaw_aspect
    (τ : ℕ→ℝ) (hτ : ∀ n,0<τ n)
    {τ₀ : ℝ} (hτ₀ : 0<τ₀) (h : Tendsto τ atTop (𝓝 τ₀))
    {B : Set ℂ} (hB : MeasurableSet B) (hBound : Bornology.IsBounded B) :
    Tendsto (fun n ↦ tvDist
      ((crossoverCenterPointProcessLaw (hτ n):Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B))
      ((crossoverCenterPointProcessLaw hτ₀:Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B))) atTop (𝓝 0) := by
  obtain ⟨l,k,hl,hk,hRatio,hTv⟩ := exists_crossoverCenterWindowDiagonal τ hτ hB hBound
  have hA : Tendsto (fun n ↦ (l n+1:ℝ)/(((1+k n:ℕ):ℝ))) atTop (𝓝 τ₀) := by
    simpa only [zero_add,sub_add_cancel] using hRatio.add h
  have hLim := (isCrossoverCenterPointProcessLaw hτ₀ l k hl hk hA).2 hB hBound
  have hSum := hTv.add hLim
  rw [add_zero] at hSum
  apply squeeze_zero (fun _ ↦ tvDist_nonneg) _ hSum
  intro n
  rw [tvDist_comm
    ((crossoverCenterSpectralLaw (l n) (k n):Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B))]
  exact tvDist_triangle _ _ _

private theorem tendsto_tvDist_crossoverCenterSpectralLaw_ginibre
    (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (hA : Tendsto (fun n ↦ (l n+1:ℝ)/(((1+k n:ℕ):ℝ))) atTop (𝓝 0))
    {B : Set ℂ} (hB : MeasurableSet B) (hBound : Bornology.IsBounded B) :
    Tendsto (fun n ↦ tvDist
      ((crossoverCenterSpectralLaw (l n) (k n):Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B))
      ((ginibreReferenceLaw:Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B))) atTop (𝓝 0) := by
  let W n := 1+k n
  let L n := l n+1
  have hLen : ∀ᶠ n in atTop,3≤L n :=
    (hl.eventually_ge_atTop 2).mono fun n hn ↦ by unfold L; omega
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
  let P n := (crossoverCenterSpectralLaw (l n) (k n)).map U
  let Q := ginibreReferenceLaw.map U
  change Tendsto (fun n ↦ tvDist (P n:Measure PlanarVagueMeasure) (Q:Measure PlanarVagueMeasure)) atTop (𝓝 0)
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hVar := theorem1_5_ringGinibreReferenceVariation (δ:=1/2) (by norm_num) (by norm_num)
    hWide hLen hB hBound (show 0<ε/4 by positivity)
  filter_upwards [hVar] with n hn
  have hz : (0:ℂ)∈bulk (1/2) := by norm_num [bulk]
  have hbd := tvDist_le_two_mul_of_forall_probReal_sub_le (P n) Q (ε:=ε/4) (fun E hE ↦ by
    have h := (hn 0 hz E hE).le
    rw [hScale n] at h
    exact h)
  rw [dist_zero_right,Real.norm_of_nonneg tvDist_nonneg]
  exact hbd.trans_lt (by linarith)

theorem tendsto_tvDist_crossoverCenterPointProcessLaw_ginibre
    (τ : ℕ→ℝ) (hτ : ∀ n,0<τ n) (h : Tendsto τ atTop (𝓝 0))
    {B : Set ℂ} (hB : MeasurableSet B) (hBound : Bornology.IsBounded B) :
    Tendsto (fun n ↦ tvDist
      ((crossoverCenterPointProcessLaw (hτ n):Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B))
      ((ginibreReferenceLaw:Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B))) atTop (𝓝 0) := by
  obtain ⟨l,k,hl,_,hRatio,hTv⟩ := exists_crossoverCenterWindowDiagonal τ hτ hB hBound
  have hA : Tendsto (fun n ↦ (l n+1:ℝ)/(((1+k n:ℕ):ℝ))) atTop (𝓝 0) := by
    simpa only [zero_add,sub_add_cancel] using hRatio.add h
  have hLim := tendsto_tvDist_crossoverCenterSpectralLaw_ginibre l k hl hA hB hBound
  have hSum := hTv.add hLim
  rw [add_zero] at hSum
  apply squeeze_zero (fun _ ↦ tvDist_nonneg) _ hSum
  intro n
  rw [tvDist_comm
    ((crossoverCenterSpectralLaw (l n) (k n):Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B))]
  exact tvDist_triangle _ _ _

end NHBandPoisson
