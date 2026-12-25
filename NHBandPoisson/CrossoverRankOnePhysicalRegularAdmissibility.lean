module

public import NHBandPoisson.CrossoverRankOnePhysicalRegularRadials

/-! A fixed compact-bulk chart makes all regular radial moments
nonzero and the exact finite augmented determinant invertible. -/

@[expose] public noncomputable section

open Filter Matrix
open scoped BigOperators Topology

namespace NHBandPoisson

theorem exists_crossoverRankOnePhysicalRegularAdmissibility
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ r : ℝ, 0<r ∧ ∃ N : ℕ, ∀ k≥N, ∀ l : ℕ, 3≤l+1 →
      ∀ a : ℂ, δ≤1-‖a‖^2 → ∀ (b y : Fin (l+1) → ℝ),
      (∀ i, |b i|+|y i|≤r) →
      (∀ i, crossoverRankOneRadialMoment k 0 (k+1:ℝ) ((‖a‖^2:ℝ):ℂ)
        (crossoverRankOneAngularFactor (y ((finRotate (l+1)).symm i)) (y i))≠0) ∧
      IsUnit (crossoverRankOneRegularSiteEdge b y (crossoverRankOneFiniteRegularMean k a y) a).det := by
  obtain ⟨r₀,s,C,hr₀,hs,hs₁,hC,N,HM⟩ := exists_crossoverRankOneRadialMoments_regular
    (sub_nonneg.mpr hδ₁) (sub_lt_self _ hδ)
  obtain ⟨C₁,K,r₁,hC₁,hK,hr₁,HI⟩ := exists_crossoverRankOneRegularSiteEdge_inverse hδ
  let r := min (min (r₀/2) (r₁/2)) (1/2)
  have hr : 0<r := lt_min (lt_min (half_pos hr₀) (half_pos hr₁)) (by norm_num)
  have h₀ : r≤r₀/2 := (min_le_left _ _).trans (min_le_left _ _)
  have h₁ : r≤r₁/2 := (min_le_left _ _).trans (min_le_right _ _)
  have h₂ : r≤1/2 := min_le_right _ _
  have hPow : Tendsto (fun k : ℕ ↦ 2*s^(k+1)) atTop (𝓝 0) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hs.le hs₁).mul_const s).const_mul 2
    simpa only [← pow_succ,zero_mul,mul_zero] using h
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.1 (hPow.eventually_le_const (half_pos hr₁))
  refine ⟨r,hr,max N N₁,?_⟩
  intro k hk l hl a ha b y hChart
  have hq : ‖a‖^2≤1-δ := by linarith only [ha]
  have hq₁ : ‖a‖^2≤1 := by linarith only [ha,hδ]
  have hb (i : Fin (l+1)) : |b i|≤r := (le_add_of_nonneg_right (abs_nonneg _)).trans (hChart i)
  have hy (i : Fin (l+1)) : |y i|≤r := (le_add_of_nonneg_left (abs_nonneg _)).trans (hChart i)
  have hM (i : Fin (l+1)) := HM k ((le_max_left _ _).trans hk) (sq_nonneg ‖a‖) hq
    (show |y ((finRotate (l+1)).symm i)|+|y i|≤r₀ from
      (add_le_add (hy _) (hy i)).trans (by linarith only [h₀]))
  refine ⟨fun i ↦ (hM i).2.1,?_⟩
  have hClose (i : Fin (l+1)) :
      ‖crossoverRankOneFiniteRegularMean k a y i-((1-‖a‖^2:ℝ):ℂ)‖≤r₁ := by
    have h := (hM i).2.2
    have hE : ‖crossoverRankOneFiniteRegularMean k a y i-crossoverRankOneRegularMean a y i‖≤2*s^(k+1) := by
      simpa only [crossoverRankOneFiniteRegularMean,crossoverRankOneRegularMean,Complex.normSq_eq_norm_sq] using h
    have hB := norm_crossoverRankOneRegularMean_sub_flat_le a y hq₁ hr.le h₂ hy i
    refine (norm_sub_le_norm_sub_add_norm_sub _ (crossoverRankOneRegularMean a y i) _).trans ?_
    have hD := add_le_add (hE.trans (hN₁ k ((le_max_right _ _).trans hk))) (hB.trans h₁)
    linarith only [hD]
  exact (HI l hl a ha b y (crossoverRankOneFiniteRegularMean k a y) hr₁.le le_rfl
    (fun i ↦ ⟨(hb i).trans (h₁.trans (by linarith only [hr₁])),(hy i).trans (h₁.trans (by linarith only [hr₁])),
      hClose i⟩)).2.1

end NHBandPoisson
