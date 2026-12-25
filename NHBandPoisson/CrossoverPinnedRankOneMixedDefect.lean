module

public import NHBandPoisson.CrossoverRankOneMixedSpecialDefectDensity
public import NHBandPoisson.CrossoverPinnedRankOneDefect
public import NHBandPoisson.CrossoverRankOneAdmissibleWindings

/-! Integrate the full two-source staircase determinant on a
pinned damaged sector. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

def crossoverPinnedRankOneMixedDefectDensity {l : ℕ} (ε : ℝ) (D : Finset (Fin (l+1)))
    (k : ℕ) (a z : ℂ) (m : ℤ)
    (Q : (Fin l→ℝ×ℝ)→Matrix (((Fin 1×Fin 1)×Fin l)⊕(Fin 1×Fin 1)) ((Fin 1×Fin 1)×Fin l) ℂ) :
    (Fin l→ℝ×ℝ)→ℝ≥0∞ :=
  let s := 2*Real.pi*(m:ℝ)
  (crossoverPinnedRankOneDefectSet s ε D).indicator fun v ↦
    crossoverRankOneMixedSpecialDefectDensity (insert (Fin.last l) D) k a z
      (Prod.fst ∘ crossoverPinnedScalarPair s v) (Prod.snd ∘ crossoverPinnedScalarPair s v) (Q v)

set_option maxHeartbeats 3100000 in
theorem exists_lintegral_crossoverPinnedRankOneMixedDefectDensity_le {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ ε₀ d r A B C₀ C K c α : ℝ, 0<ε₀ ∧ 0<d ∧ 0<r ∧ r<1 ∧
      0<A ∧ 0<B ∧ 0<C₀ ∧ 0<C ∧ 1≤K ∧ 0<c ∧ c≤1 ∧ 0<α ∧ ∃ N : ℕ,
      ∀ k≥N, ∀ l : ℕ, 3≤l+1 → ∀ a z : ℂ, δ≤1-‖a‖^2 → δ≤1-‖z‖^2 →
      |‖z‖^2-‖a‖^2|≤d → ∀ ε ∈ Icc 0 ε₀, ∀ (D : Finset (Fin (l+1))) (m : ℤ),
      let X := Fin 1×Fin 1
      let I := X×Fin l
      let s := 2*Real.pi*(m:ℝ)
      let b (v : Fin l→ℝ×ℝ) := Prod.fst ∘ crossoverPinnedScalarPair s v
      ∀ Q : (Fin l→ℝ×ℝ)→Matrix (I⊕X) I ℂ,
      (∀ v, Matrix.fromCols (Q v) (ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame (b v))*
        ginibreCycleNormalColumns l)∈Matrix.unitaryGroup (I⊕X) ℂ) →
      let L := ((l+1:ℕ):ℝ)
      let W := (k+1:ℝ)
      C≤α*W →
      let q := ‖a‖^2
      let q' := ‖z‖^2
      let E := insert (Fin.last l) D
      let S := crossoverRegularScalarEdges E
      let F₀ := ginibreAdjacentSumOn S (finRotate (l+1)) (crossoverPositiveScalarRemainder q ∘ ginibreEuclideanClip ε)
      let F₁ := ginibreAdjacentSumOn S (finRotate (l+1)) (crossoverCompactScalarRemainder q' ∘ ginibreEuclideanClip ε)
      (∫⁻ v,crossoverPinnedRankOneMixedDefectDensity ε D k a z m Q v) ≤
        ENNReal.ofReal (A*L^2*‖(ginibreFlatAugmentedSiteEdge (l+1) a).det‖*(K*L)^(6*E.card)*
          (crossoverRadialGammaConstant k W q')^(l+1)*
          Real.exp (C₀*L*(|q'-q|+r^(k+1))+B*L*‖z-a‖)) *
        (crossoverRetainedScalarLikelihood q c W C (-W) E F₀ *
          crossoverRetainedScalarLikelihood q' c W C W E F₁ *
          crossoverDroppedDefectCoordinateMass D (Fin.last l) (α*W) C ε) := by
  obtain ⟨ε₀,d,r,A,B,C₀,C,K,c,α,hε₀,hd,hr,hr',hA,hB,hC₀,hC,hK,hc,hc₁,hα,N,H⟩ :=
    exists_crossoverRankOneMixedSpecialDefectDensity_le hδ hδ₁
  refine ⟨ε₀,d,r,A,B,C₀,C,K,c,α,hε₀,hd,hr,hr',hA,hB,hC₀,hC,hK,hc,hc₁,hα,N,?_⟩
  intro k hk l hl a z₀ ha hz₀ hGap ε hε D m X I s b₀ Q hQ L W hWidth q q' E S F₀ F₁
  let M := ENNReal.ofReal
    (A*L^2*‖(ginibreFlatAugmentedSiteEdge (l+1) a).det‖*(K*L)^(6*E.card)*
      (crossoverRadialGammaConstant k W q')^(l+1)*
      Real.exp (C₀*L*(|q'-q|+r^(k+1))+B*L*‖z₀-a‖))
  let V₀ := crossoverRetainedScalarExponent q c W C (-W) E F₀
  let V₁ := crossoverRetainedScalarExponent q' c W C W E F₁
  let L₀ := fun x ↦ ENNReal.ofReal (Real.exp (V₀ x))
  let L₁ := fun x ↦ ENNReal.ofReal (Real.exp (V₁ x))
  let R := crossoverPinnedRankOneMixedDefectDensity ε D k a z₀ m Q
  let F (v : Fin l→ℝ×ℝ) := crossoverRankOneMixedSpecialDefectDensity E k a z₀
    (Prod.fst ∘ crossoverPinnedScalarPair s v) (Prod.snd ∘ crossoverPinnedScalarPair s v) (Q v)
  have hR (v : Fin l→ℝ×ℝ) : R v=(crossoverPinnedRankOneDefectSet s ε D).indicator F v := rfl
  let p := Fin.last l
  have hW : 0 < W := by unfold W; positivity
  have hF₀ : Measurable F₀ := by
    exact Finset.measurable_fun_sum _ fun _ _ ↦
      (measurable_crossoverPositiveScalarRemainder q).comp
        ((contDiff_ginibreEuclideanClip ε).continuous.measurable.comp (ginibreAdjacentCoordinateMap _ _).continuous.measurable)
  have hF₁ : Measurable F₁ := by
    exact Finset.measurable_fun_sum _ fun _ _ ↦
      (measurable_crossoverCompactScalarRemainder q').comp
        ((contDiff_ginibreEuclideanClip ε).continuous.measurable.comp (ginibreAdjacentCoordinateMap _ _).continuous.measurable)
  have hL₀ : Measurable L₀ := (Real.continuous_exp.measurable.comp
    (measurable_crossoverRetainedScalarExponent _ _ _ _ _ _ _ hF₀)).ennreal_ofReal
  have hL₁ : Measurable L₁ := (Real.continuous_exp.measurable.comp
    (measurable_crossoverRetainedScalarExponent _ _ _ _ _ _ _ hF₁)).ennreal_ofReal
  have hSupp (z : Fin l → ℝ × ℝ) (hz : R z ≠ 0) : z ∈ crossoverPinnedRankOneDefectSet s ε D := by
    by_contra h
    exact hz ((hR z).trans (indicator_of_notMem h F))
  have hSupp' (z : Fin l → ℝ × ℝ) (hz : R z ≠ 0) (hp : p ∈ D) :
      ε ≤ |(crossoverPinnedLastPair s z).1| ∨ ε ≤ |(crossoverPinnedLastPair s z).2| := by
    simpa only [p,crossoverPinnedScalarPair,Fin.lastCases_last] using (hSupp z hz).2.1 p hp
  have hPoint (z : Fin l → ℝ × ℝ) :
      let u := crossoverPinnedDefectSplit D z
      let x := crossoverPinnedLastPair s z
      let w (t : ℝ) := Real.exp (-3*(α*W)*crossoverDefectPenalty t+C*|t|)
      R z ≤ M*ENNReal.ofReal (w x.1*w x.2)*
        crossoverDefectCoordinateDensity (D.erase p) (α*W) C ε u.1*
        (L₀ (fun j ↦ (u.2 j).1)*L₁ (fun j ↦ (u.2 j).2)) := by
    intro u x w
    by_cases hz : z ∈ crossoverPinnedRankOneDefectSet s ε D
    · let v := crossoverPinnedScalarPair s z
      let b := Prod.fst ∘ v
      let y := Prod.snd ∘ v
      let g (x : ℝ) := -3*(α*W)*crossoverDefectPenalty x+C*|x|
      let x₀ (i : Fin l) := (z i).1
      have hb : Fin.snoc (α:=fun _ ↦ ℝ) x₀ (-∑ i,x₀ i)=b := by
        funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [b,v,crossoverPinnedScalarPair,crossoverPinnedLastPair,x₀]
        · simp [b,v,crossoverPinnedScalarPair,x₀]
      have hy : (∑ i,y i)=2*Real.pi*(m:ℝ) := sum_crossoverPinnedScalarPair_snd s z
      have hGood (i : Fin (l+1)) (hi : i ∉ E) : |b i| ≤ ε ∧ |y i| ≤ ε :=
        hz.1 i (fun h ↦ hi (Finset.mem_insert_of_mem h))
      have h := H k hk l hl a z₀ ha hz₀ hGap ε hε.2 x₀ y m E
      dsimp only at h
      rw [hb] at h
      have h' := h hy hGood hz.2.2 (Q z) (hQ z)
      change crossoverRankOneMixedSpecialDefectDensity E k a z₀ b y (Q z) ≤
        M*ENNReal.ofReal (Real.exp (V₀ (fun i ↦ b i.val)+V₁ (fun i ↦ y i.val)+
          ∑ i ∈ E, (g (b i)+g (y i)))) at h'
      rw [hR,indicator_of_mem hz]
      refine h'.trans_eq ?_
      have hBad (i : D.erase p) : u.1 i = v i.val := crossoverPinnedDefectSplit_pair_bad s D z i
      have hReg (i : {i : Fin (l+1) // i ∉ E}) : u.2 i = v i.val := crossoverPinnedDefectSplit_pair_good s D z i
      have hE : E = insert p (D.erase p) := by ext i; simp [E,p] <;> tauto
      have hp : p ∉ D.erase p := Finset.notMem_erase _ _
      have hSum : (∑ i ∈ E, (g (b i)+g (y i))) =
          (g x.1+g x.2)+∑ i : D.erase p, (g (u.1 i).1+g (u.1 i).2) := by
        rw [hE,Finset.sum_insert hp,← Finset.sum_coe_sort (s := D.erase p)
          (f := fun i ↦ g (b i)+g (y i))]
        have hLast : v p = x := Fin.lastCases_last
        simp only [hBad,b,y,Function.comp_apply,hLast]
      have hSupport : ∀ i : D.erase p, ε ≤ |(u.1 i).1| ∨ ε ≤ |(u.1 i).2| := by
        intro i
        rw [hBad]
        exact hz.2.1 _ (Finset.mem_of_mem_erase i.property)
      have hWeight : crossoverDefectCoordinateDensity (D.erase p) (α*W) C ε u.1 =
          ENNReal.ofReal (Real.exp (∑ i : D.erase p, (g (u.1 i).1+g (u.1 i).2))) := by
        unfold crossoverDefectCoordinateDensity
        rw [indicator_of_mem (show u.1 ∈ {z | ∀ i : D.erase p, ε ≤ |(z i).1| ∨ ε ≤ |(z i).2|}
          from hSupport),Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
      rw [hSum,hWeight]
      simp only [L₀,L₁,hReg,b,y,Function.comp_apply]
      change _ = M*ENNReal.ofReal (Real.exp (g x.1)*Real.exp (g x.2))*_ * _
      simp only [Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _),
        ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
      ac_rfl
    · rw [hR,indicator_of_notMem hz]
      exact zero_le
  have hInt := lintegral_crossoverPinnedDefectSector_le D R M (mul_nonneg hα.le hW.le) hC.le
    hWidth hε.1 L₀ L₁ hL₀ hL₁ hSupp' hPoint
  rw [lintegral_crossoverRetainedScalarExponent,lintegral_crossoverRetainedScalarExponent] at hInt
  change (∫⁻ z, R z) ≤ M*(crossoverRetainedScalarLikelihood q c W C (-W) E F₀ *
    crossoverRetainedScalarLikelihood q' c W C W E F₁ *
    crossoverDroppedDefectCoordinateMass D (Fin.last l) (α*W) C ε)
  exact hInt.trans_eq (by ac_rfl)

end NHBandPoisson
