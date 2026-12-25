module

public import NHBandPoisson.CrossoverRankOneRadialDeterminantTransfer

/-! Changing the ordinary radial source at a fixed bulk pin preserves
the regular inverse bound and costs an extensive logarithmic error. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped BigOperators Matrix.Norms.L2Operator Topology

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)

theorem norm_crossoverRankOneRegularMean_sub_test_le
    (a z : ℂ) (y : J→ℝ) (hy : ∀ i, |y i|≤1/2) (i : J) :
    ‖crossoverRankOneRegularMean z y i-crossoverRankOneRegularMean a y i‖≤
      2*|‖z‖^2-‖a‖^2| := by
  let T := crossoverRankOneAngularFactor (y ((finRotate (l+1)).symm i)) (y i)
  have hT : ‖T-1‖≤1/3 := (norm_crossoverRankOneAngularFactor_sub_one_le _ _).trans
    (by linarith only [hy ((finRotate (l+1)).symm i),hy i])
  have hNZ : 2/3≤‖T‖ := by
    have h := norm_sub_norm_le (1:ℂ) T
    rw [norm_one,← norm_sub_rev T 1] at h
    linarith only [h,hT]
  have ht : 0<‖T‖ := (by norm_num : (0:ℝ)<2/3).trans_le hNZ
  change ‖1-(Complex.normSq z:ℂ)/T-(1-(Complex.normSq a:ℂ)/T)‖≤_
  have h : 1-(Complex.normSq z:ℂ)/T-(1-(Complex.normSq a:ℂ)/T)=
      -((Complex.normSq z:ℂ)-(Complex.normSq a:ℂ))/T := by rw [neg_div,sub_div]; ring
  rw [h,norm_div,norm_neg,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  refine (div_le_iff₀ ht).mpr ?_
  nlinarith only [mul_nonneg (abs_nonneg (‖z‖^2-‖a‖^2))
    (show 0≤2*‖T‖-1 by linarith only [hNZ])]

theorem exists_norm_crossoverRankOneFiniteRegularMean_sub_pin_le
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ η r : ℝ, 0<η ∧ 0<r ∧ r<1 ∧ ∃ N : ℕ,
      ∀ k≥N, ∀ l : ℕ, ∀ a z : ℂ, δ≤1-‖z‖^2 → ∀ (y : Fin (l+1)→ℝ),
      (∀ i, |y i|≤η) → ∀ i,
      ‖crossoverRankOneFiniteRegularMean k z y i-crossoverRankOneRegularMean a y i‖≤
        2*(|‖z‖^2-‖a‖^2|+r^(k+1)) := by
  obtain ⟨η,r,C,hη,hr,hr',hC,N,H⟩ := exists_crossoverRankOneRadialMoments_regular
    (sub_nonneg.mpr hδ₁) (sub_lt_self _ hδ)
  let β := min (1/2:ℝ) (η/2)
  refine ⟨β,r,lt_min (by norm_num) (half_pos hη),hr,hr',N,?_⟩
  intro k hk l a z hz y hy i
  have hqz : ‖z‖^2≤1-δ := by linarith only [hz]
  have hAng : |y ((finRotate (l+1)).symm i)|+|y i|≤η := by
    have hβ : β≤η/2 := min_le_right _ _
    linarith only [hy ((finRotate (l+1)).symm i),hy i,hβ]
  have hRad : ‖crossoverRankOneFiniteRegularMean k z y i-crossoverRankOneRegularMean z y i‖≤
      2*r^(k+1) := by
    simpa only [crossoverRankOneFiniteRegularMean,crossoverRankOneRegularMean,
      Complex.normSq_eq_norm_sq] using (H k hk (sq_nonneg ‖z‖) hqz hAng).2.2
  calc
    _ = ‖(crossoverRankOneFiniteRegularMean k z y i-crossoverRankOneRegularMean z y i)+
        (crossoverRankOneRegularMean z y i-crossoverRankOneRegularMean a y i)‖ := by
      rw [sub_add_sub_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ 2*r^(k+1)+2*|‖z‖^2-‖a‖^2| := add_le_add hRad
      (norm_crossoverRankOneRegularMean_sub_test_le a z y (fun j ↦ (hy j).trans (min_le_left _ _)) i)
    _ = _ := by ring

set_option maxHeartbeats 1800000 in
theorem exists_crossoverRankOneRegularSiteEdge_mixed_radial_log_error
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ ε d r C K : ℝ, 0<ε ∧ 0<d ∧ 0<r ∧ r<1 ∧ 0<C ∧ 1≤K ∧ ∃ N : ℕ,
      ∀ k≥N, ∀ l : ℕ, 3≤l+1 → ∀ a z : ℂ, δ≤1-‖a‖^2 → δ≤1-‖z‖^2 →
        |‖z‖^2-‖a‖^2|≤d → ∀ (b y : Fin (l+1)→ℝ),
        (∀ i, |b i|≤ε ∧ |y i|≤ε) →
        let D := crossoverRankOneRegularSiteEdge b y (crossoverRankOneRegularMean a y) a
        let A := crossoverRankOneRegularSiteEdge b y (crossoverRankOneFiniteRegularMean k z y) a
        IsUnit A.det ∧ ‖A⁻¹‖≤K ∧ ∃ ζ : ℂ, A.det=D.det*Complex.exp ζ ∧
          ‖ζ‖≤C*((l+1:ℕ):ℝ)*(|‖z‖^2-‖a‖^2|+r^(k+1)) := by
  obtain ⟨η,r,hη,hr,hr',N,H⟩ := exists_norm_crossoverRankOneFiniteRegularMean_sub_pin_le hδ hδ₁
  obtain ⟨B,K,α,hB,hK,hα,HI⟩ := exists_crossoverRankOneRegularSiteEdge_inverse hδ
  let ε := min (min α (1/2)) η
  let d := (8*K)⁻¹
  have hK₀ : 0<K := zero_lt_one.trans_le hK
  have hε : 0<ε := lt_min (lt_min hα (by norm_num)) hη
  have hεI : ε≤α := (min_le_left _ _).trans (min_le_left _ _)
  have hε₁ : ε≤1/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε₂ : ε≤η := min_le_right _ _
  have hPow := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').mul_const r).const_mul (2*K)
  simp only [← pow_succ,zero_mul,mul_zero] at hPow
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.1 (hPow.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)))
  refine ⟨ε,d,r,4*K,2*K,hε,by unfold d; positivity,hr,hr',by positivity,by linarith,
    max N N₁,?_⟩
  intro k hk l hL a z ha hz hGap b y hLocal D A
  let x := |‖z‖^2-‖a‖^2|
  let ρ := 2*(x+r^(k+1))
  have hqa : ‖a‖^2≤1-δ := by linarith only [ha]
  have ha' : ‖a‖^2≤1 := by linarith only [hδ,hqa]
  have hDiff (i : Fin (l+1)) :
      ‖crossoverRankOneFiniteRegularMean k z y i-crossoverRankOneRegularMean a y i‖≤ρ :=
    H k ((le_max_left _ _).trans hk) l a z hz y (fun i ↦ (hLocal i).2.trans hε₂) i
  have hSize (i : Fin (l+1)) : |b i|≤ε ∧ |y i|≤ε ∧
      ‖crossoverRankOneRegularMean a y i-((1-‖a‖^2:ℝ):ℂ)‖≤ε :=
    ⟨(hLocal i).1,(hLocal i).2,
      norm_crossoverRankOneRegularMean_sub_flat_le a y ha' hε.le hε₁ (fun i ↦ (hLocal i).2) i⟩
  obtain ⟨_,hUnit,hInv⟩ := HI l hL a ha b y (crossoverRankOneRegularMean a y) hε.le hεI hSize
  have hPart₁ : 2*K*x≤1/4 := by
    have h := mul_le_mul_of_nonneg_left hGap (show 0≤2*K by positivity)
    have hd : 2*K*d=1/4 := by unfold d; field_simp; ring
    exact h.trans_eq hd
  have hPart₂ : 2*K*r^(k+1)≤1/4 := (hN₁ k ((le_max_right _ _).trans hk)).le
  have hSmall : K*ρ≤1/2 := by unfold ρ; nlinarith only [hPart₁,hPart₂]
  have hρ : 0≤ρ := by unfold ρ x; positivity
  have hm : ‖A-D‖≤ρ := by
    change ‖crossoverRankOneRegularSiteEdge b y (crossoverRankOneFiniteRegularMean k z y) a-
        crossoverRankOneRegularSiteEdge b y (crossoverRankOneRegularMean a y) a‖≤ρ
    rw [crossoverRankOneRegularSiteEdge_sub_radials,Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg hρ).mpr
    rintro (i|i)
    · exact hDiff i
    · simpa only [Sum.elim_inr,norm_zero] using hρ
  have hPert : ‖D⁻¹‖*‖A-D‖≤1/2 :=
    (mul_le_mul hInv hm (norm_nonneg _) hK₀.le).trans hSmall
  obtain ⟨hU,hAinv⟩ := isUnit_det_ginibrePerturbed_and_inverse_le D A hUnit (by norm_num) hPert
  obtain ⟨u,hu,hBound⟩ := exists_crossoverRankOneRegularSiteEdge_radial_log_error a b y
    (crossoverRankOneRegularMean a y) (crossoverRankOneFiniteRegularMean k z y)
    hK₀.le hρ hSmall hDiff hUnit hInv
  norm_num at hAinv
  exact ⟨hU,hAinv.trans (mul_le_mul_of_nonneg_left hInv (by norm_num)),u,hu,
    hBound.trans_eq (by unfold ρ x; ring)⟩

end NHBandPoisson
