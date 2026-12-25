module

public import NHBandPoisson.CrossoverRankOneDefectGrades
public import NHBandPoisson.CrossoverRankOneDefectRadiusProduct
public import NHBandPoisson.CrossoverRankOneClippedInverseSums

/-! The actual mixed Schur determinant on a damaged chart retains the
factorial staircase control, with explicit local radial penalties. -/

@[expose] public noncomputable section

open Matrix Filter Polynomial
open scoped BigOperators Matrix.Norms.L2Operator Topology

namespace NHBandPoisson

set_option maxHeartbeats 3000000 in
theorem exists_norm_crossoverRankOneMixedSiteDeterminant_defect_le
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ ε d r A B C K : ℝ, 0<ε ∧ 0<d ∧ 0<r ∧ r<1 ∧
      0<A ∧ 0<B ∧ 0<C ∧ 0<K ∧ ∃ N : ℕ,
      ∀ k≥N, ∀ l : ℕ, 3≤l+1 → ∀ a z : ℂ, δ≤1-‖a‖^2 → δ≤1-‖z‖^2 →
      |‖z‖^2-‖a‖^2|≤d →
      ∀ (x : Fin l→ℝ) (y : Fin (l+1)→ℝ) (m : ℤ) (D : Finset (Fin (l+1))) (R : Fin (l+1)→ℂ),
      let b := Fin.snoc (α:=fun _ ↦ ℝ) x (-∑ i,x i)
      (∑ i,y i)=2*Real.pi*(m:ℝ) → (∀ i∉D, |b i|≤ε ∧ |y i|≤ε) →
      let X := Fin 1 × Fin 1
      let P := X × Fin l
      ∀ Q : Matrix (P⊕X) P ℂ,
      Matrix.fromCols Q (ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)*
        ginibreCycleNormalColumns l)∈Matrix.unitaryGroup (P⊕X) ℂ →
      let L := ((l+1:ℕ):ℝ)
      let b₀ := crossoverCutScalarIncrements D b
      let y₀ := crossoverCutScalarIncrements D y
      let M := crossoverRankOneMixedRadialField D k (‖z‖^2) y R
      let Γ := C*((∑ i∈D,|b i|)+(∑ i,(b₀ i)^2)+(∑ i,(y₀ i)^2)+
        L*(|‖z‖^2-‖a‖^2|+r^(k+1)))
      ‖crossoverRankOneMixedSiteDeterminant b y a z Q M‖≤
        A*L^2*‖(ginibreFlatAugmentedSiteEdge (l+1) a).det‖*(K*L)^(6*D.card)*
          Real.exp (Γ+4*(∑ i,|b i|)+4*(∑ i∈D,|b i|)+B*L*‖z-a‖)*
          (∏ i∈crossoverRankOneRadialDefectSites D, (1+‖R i‖))^2 := by
  obtain ⟨ε₁,d₁,C,K₁,r,hε₁,hd₁,hC,hK₁,hr,hr',N₁,H₁⟩ :=
    exists_crossoverRankOneTwoEnergyDefectRadialComparison hδ hδ₁
  obtain ⟨η,r₂,hη,hr₂,hr₂',N₂,H₂⟩ := exists_norm_crossoverRankOneFiniteRegularMean_sub_pin_le hδ hδ₁
  obtain ⟨ε₂,K₂,hε₂,hK₂,HI⟩ := exists_crossoverRankOneClippedSiteEdge_inverse_sums hδ
  obtain ⟨A,hA,HG⟩ := exists_norm_eval_crossoverRankOneFlatSourcePolynomial_defects_le hK₂
  let ε := min (min ε₁ η) (min (ε₂/4) (1/2))
  let d := min d₁ (ε₂/8)
  let K := 2*(1+4*K₂)*((1+240*Real.sqrt 6)*Real.exp (2*ε))
  have hε : 0<ε := lt_min (lt_min hε₁ hη) (lt_min (by positivity) (by norm_num))
  have hd : 0<d := lt_min hd₁ (by positivity)
  have hε₁' : ε≤ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hεη : ε≤η := (min_le_left _ _).trans (min_le_right _ _)
  have hε₂' : ε≤ε₂/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hεH : ε≤1/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hPow := (tendsto_pow_atTop_nhds_zero_of_lt_one hr₂.le hr₂').mul_const r₂
  simp only [← pow_succ,zero_mul] at hPow
  obtain ⟨N₃,hN₃⟩ := eventually_atTop.1 (hPow.eventually (gt_mem_nhds (show 0<ε₂/8 by positivity)))
  refine ⟨ε,d,r,A,8*K₂,C,K,hε,hd,hr,hr',hA,by positivity,hC,by unfold K; positivity,
    max (max N₁ N₂) N₃,?_⟩
  intro k hk l hl a z ha hz hGap x y m D R b hy hGood X P Q hQ L b₀ y₀ M Γ
  let R₀ := crossoverRankOneRadialMeanField k (‖z‖^2) y₀
  let f := crossoverRankOneSiteEdgeEquiv l
  let F₀ := crossoverAugmentedDefectRows 1 D
  let F := F₀.map f.symm.toEmbedding
  let A₀ := crossoverRankOneLocalGauged b₀ y₀ R₀ a
  let A₁ := crossoverRankOneLocalGauged b y M a
  let E := (A₁-A₀).submatrix f f
  let D₀ := ginibreFlatAugmentedSiteEdge (l+1) a
  let DC := crossoverRankOneRegularSiteEdge b₀ y₀ R₀ a
  let DN := crossoverRankOneRegularSiteEdge b y M a
  have hk12 : max N₁ N₂≤k := (le_max_left _ _).trans hk
  have hk3 : N₃≤k := (le_max_right _ _).trans hk
  have ha₁ : ‖a‖^2≤1 := by linarith only [ha,hδ]
  have ha₀ : ‖a‖≤1 := by nlinarith only [norm_nonneg a,ha₁,sq_nonneg (‖a‖-1)]
  have hCut (i : Fin (l+1)) : |b₀ i|≤ε ∧ |y₀ i|≤ε := by
    by_cases hi : i∈D
    · simp [b₀,y₀,crossoverCutScalarIncrements,hi,hε.le]
    · simpa [b₀,y₀,crossoverCutScalarIncrements,hi] using hGood i hi
  have hLocal (i : Fin (l+1)) : ‖R₀ i-((1-‖a‖^2:ℝ):ℂ)‖≤ε₂ := by
    have hMean := H₂ k ((le_max_right _ _).trans hk12) l a z hz y₀
      (fun j ↦ (hCut j).2.trans hεη) i
    have hId : R₀ i=crossoverRankOneFiniteRegularMean k z y₀ i := by
      simp only [R₀,crossoverRankOneRadialMeanField,crossoverRankOneFiniteRegularMean,
        Complex.normSq_eq_norm_sq]
    rw [← hId] at hMean
    have hFlat := norm_crossoverRankOneRegularMean_sub_flat_le a y₀ ha₁ hε.le hεH
      (fun j ↦ (hCut j).2) i
    have hGap' : |‖z‖^2-‖a‖^2|≤ε₂/8 := hGap.trans (min_le_right _ _)
    have hTail : r₂^(k+1)<ε₂/8 := hN₃ k hk3
    calc
      _ = ‖(R₀ i-crossoverRankOneRegularMean a y₀ i)+
          (crossoverRankOneRegularMean a y₀ i-((1-‖a‖^2:ℝ):ℂ))‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := (add_le_add hMean hFlat).trans (by linarith only [hGap',hTail,hε₂',hε₂])
  have hε' : ε≤ε₂ := hε₂'.trans (by linarith only [hε₂])
  obtain ⟨hUnit,_,hRow,hCol⟩ := HI l hl a ha b₀ y₀ R₀
    (fun j ↦ ⟨(hCut j).1.trans hε',(hCut j).2.trans hε',hLocal j⟩)
  have hb : (∑ i,b i)=0 := by
    unfold b
    rw [Fin.sum_univ_castSucc]
    simp
  obtain ⟨hR₀,hR,_,_,hDet⟩ := H₁ k ((le_max_left _ _).trans hk12) l hl a z ha hz
    (hGap.trans (min_le_left _ _)) b y D hb
    (fun j hj ↦ ⟨(hGood j hj).1.trans hε₁',(hGood j hj).2.trans hε₁'⟩)
  have hD₀ : IsUnit D₀.det := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l a hδ ha).1
  have hDetDC : DC.det=A₀.det := Matrix.det_submatrix_equiv_self f A₀
  have hFlat : D₀.det=(ginibreRingGaugedAugmentedFlat l 1 a).det := by
    unfold D₀
    rw [← crossoverRankOneSiteEdgeEquiv_flat l a,Matrix.det_submatrix_equiv_self]
  have hRatio : ‖DC.det/D₀.det‖≤Real.exp Γ := by
    rw [norm_div,hDetDC]
    apply (div_le_iff₀ (norm_pos_iff.mpr hD₀.ne_zero)).mpr
    rw [hFlat,mul_comm]
    exact hDet
  have hE (i : Fin (l+1)⊕Fin (l+1)) (hi : i∉F) (j : Fin (l+1)⊕Fin (l+1)) : E i j=0 := by
    have hs : f i∉F₀ := fun h ↦ hi (Finset.mem_map.mpr ⟨f i,h,f.symm_apply_apply i⟩)
    change (A₁-A₀) (f i) (f j)=0
    rw [Matrix.sub_apply,sub_eq_zero]
    exact crossoverRankOneMixedRadial_rows_eq_of_notMem_at_energy D k a (‖z‖^2) b y R
      (f i) hs (f j)
  have hDN : DC+E=DN := by
    ext i j
    change A₀ (f i) (f j)+(A₁-A₀) (f i) (f j)=A₁ (f i) (f j)
    rw [Matrix.sub_apply]
    ring
  have hGrade := HG l x y (z-a) D₀.det DC E F hUnit hRow hCol hE Γ hRatio
  rw [hDN] at hGrade
  have hRad := prod_crossoverRankOneDefectRowRadius_le D k a (‖z‖^2) b y R
    ha₀ hε.le hK₂ (fun i hi ↦ (hGood i hi).1) hR hR₀
  have hBridge := crossoverRankOneMixedSiteDeterminant_eq_flatSourcePolynomial x y m hy Q M a z
    D₀.det hD₀.ne_zero hQ
  rw [hBridge,norm_mul,norm_mul,norm_mul,norm_pow,Complex.norm_natCast,
    norm_crossoverNormalBorderSign,mul_one]
  refine (mul_le_mul_of_nonneg_left hGrade (by positivity)).trans ?_
  let J := Γ+4*(∑ i,|b i|)+(8*K₂)*L*‖z-a‖
  let U := ∏ i∈F, (1+(crossoverDefectRowRadius K₂ F E i)⁻¹)
  let V := (∏ i∈crossoverRankOneRadialDefectSites D, (1+‖R i‖))^2
  change L^2*‖D₀.det‖*(A*2^F.card*Real.exp J*U)≤_
  calc
    _ = L^2*‖D₀.det‖*(A*Real.exp J)*(2^F.card*U) := by ring
    _ ≤ L^2*‖D₀.det‖*(A*Real.exp J)*((K*L)^(6*D.card)*Real.exp (4*(∑ i∈D,|b i|))*V) :=
      mul_le_mul_of_nonneg_left hRad (by positivity)
    _ = _ := by
      rw [show Γ+4*(∑ i,|b i|)+4*(∑ i∈D,|b i|)+(8*K₂)*L*‖z-a‖=
        J+4*(∑ i∈D,|b i|) by unfold J; ring,
        Real.exp_add J (4*(∑ i∈D,|b i|))]
      change _=A*L^2*‖D₀.det‖*(K*L)^(6*D.card)*
        (Real.exp J*Real.exp (4*(∑ i∈D,|b i|)))*V
      ring

end NHBandPoisson
