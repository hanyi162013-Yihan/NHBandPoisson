module

public import NHBandPoisson.CrossoverRankOneMixedFlatGrade
public import NHBandPoisson.CrossoverRankOneMixedRegularDeterminant
public import NHBandPoisson.CrossoverRankOneRegularInverseSums

/-! On a narrow regular chart the flat-normalized mixed determinant
grades have a uniform pointwise factorial majorant. -/

@[expose] public noncomputable section

open Matrix Filter Polynomial
open scoped BigOperators Topology

namespace NHBandPoisson

set_option maxHeartbeats 2700000 in
theorem exists_norm_coeff_crossoverRankOneMixedRegularGrade_le
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ ε d r A B C : ℝ, 0<ε ∧ 0<d ∧ 0<r ∧ r<1 ∧ 0<A ∧ 0<B ∧ 0<C ∧ ∃ N : ℕ,
      ∀ k≥N, ∀ l : ℕ, 3≤l+1 → ∀ a z : ℂ, δ≤1-‖a‖^2 → δ≤1-‖z‖^2 →
      |‖z‖^2-‖a‖^2|≤d → ∀ (x : Fin l→ℝ) (y : Fin (l+1)→ℝ) (m : ℤ),
      let b := Fin.snoc (α:=fun _ ↦ ℝ) x (-∑ i,x i)
      (∑ i,y i)=2*Real.pi*(m:ℝ) →
      (∀ i, |b i|≤ε ∧ |y i|≤ε) → ∀ p,
      let D := crossoverRankOneRegularSiteEdge b y (crossoverRankOneFiniteRegularMean k z y) a
      let D₀ := ginibreFlatAugmentedSiteEdge (l+1) a
      let Γ := C*((∑ i, ((b i)^2+(y i)^2))+
        ((l+1:ℕ):ℝ)*(|‖z‖^2-‖a‖^2|+r^(k+1)))
      ‖(crossoverRankOneFlatSourcePolynomial x y (z-a) D₀.det D).coeff p‖≤
        A*Real.exp (Γ+3*ginibreScalarDiagonalIntervalSupport 1 x+
          ginibreScalarDiagonalIntervalSupport p x)*
          ((B*((l+1:ℕ):ℝ)*‖z-a‖)^p/(p.factorial:ℝ)) := by
  obtain ⟨ε₁,d₁,r,C,hε₁,hd₁,hr,hr',hC,N₁,H₁⟩ :=
    exists_norm_crossoverRankOneMixedRegularDeterminant_ratio_le hδ hδ₁
  obtain ⟨η,r₂,hη,hr₂,hr₂',N₂,H₂⟩ :=
    exists_norm_crossoverRankOneFiniteRegularMean_sub_pin_le hδ hδ₁
  obtain ⟨ε₂,K,hε₂,hK,HInv⟩ := exists_crossoverRankOneRegularSiteEdge_inverse_sums hδ
  let ε := min (min ε₁ η) (min (ε₂/4) (1/2))
  let d := min d₁ (ε₂/8)
  have hε : 0<ε := lt_min (lt_min hε₁ hη) (lt_min (by positivity) (by norm_num))
  have hd : 0<d := lt_min hd₁ (by positivity)
  have hεD : ε≤ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hεM : ε≤η := (min_le_left _ _).trans (min_le_right _ _)
  have hεI : ε≤ε₂/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hεH : ε≤1/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hPow := (tendsto_pow_atTop_nhds_zero_of_lt_one hr₂.le hr₂').mul_const r₂
  simp only [← pow_succ,zero_mul] at hPow
  obtain ⟨N₃,hN₃⟩ := eventually_atTop.1 (hPow.eventually (gt_mem_nhds (show 0<ε₂/8 by positivity)))
  obtain ⟨A,hA,HG⟩ := norm_coeff_crossoverRankOneFlatSourcePolynomial_le hK hK.le
  refine ⟨ε,d,r,A,4*K,C,hε,hd,hr,hr',hA,by positivity,hC,max (max N₁ N₂) N₃,?_⟩
  intro k hk l hL a z ha hz hGap x y m b hy hLocal p D D₀ Γ
  have hk12 : max N₁ N₂≤k := (le_max_left _ _).trans hk
  have hk3 : N₃≤k := (le_max_right _ _).trans hk
  have ha' : ‖a‖^2≤1 := by linarith only [ha,hδ]
  let R := crossoverRankOneFiniteRegularMean k z y
  have hSize (i : Fin (l+1)) : ‖R i-((1-‖a‖^2:ℝ):ℂ)‖≤ε₂ := by
    have hMean := H₂ k ((le_max_right _ _).trans hk12) l a z hz y
      (fun j ↦ (hLocal j).2.trans hεM) i
    have hFlat := norm_crossoverRankOneRegularMean_sub_flat_le a y ha' hε.le hεH
      (fun j ↦ (hLocal j).2) i
    have hGap' : |‖z‖^2-‖a‖^2|≤ε₂/8 := hGap.trans (min_le_right _ _)
    have hTail : r₂^(k+1)<ε₂/8 := hN₃ k hk3
    calc
      _ = ‖(R i-crossoverRankOneRegularMean a y i)+
          (crossoverRankOneRegularMean a y i-((1-‖a‖^2:ℝ):ℂ))‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := (add_le_add hMean hFlat).trans (by linarith only [hGap',hTail,hεI,hε₂])
  have hε' : ε≤ε₂ := hεI.trans (by linarith only [hε₂])
  obtain ⟨hD,hInv,hRow,hCol⟩ := HInv l a ha b y R m hy
    (fun j ↦ ⟨(hLocal j).1.trans hε',(hLocal j).2.trans hε',hSize j⟩)
  have hSum : (∑ j,b j)=0 := by
    unfold b
    rw [Fin.sum_univ_castSucc]
    simp
  have hRatio : ‖D.det/D₀.det‖≤Real.exp Γ :=
    H₁ k ((le_max_left _ _).trans hk12) l hL a z ha hz (hGap.trans (min_le_left _ _))
      b y m hSum hy (fun j ↦ ⟨(hLocal j).1.trans hεD,(hLocal j).2.trans hεD⟩)
  exact HG l p x y (z-a) D₀.det D hD hInv hRow hCol Γ hRatio

end NHBandPoisson
