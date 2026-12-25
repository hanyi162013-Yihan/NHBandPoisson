module

public import NHBandPoisson.CrossoverArcCompanionDefectDensity
public import NHBandPoisson.CrossoverPinnedRankOneDefect
public import NHBandPoisson.CrossoverRankOneAdmissibleWindings

/-! Integrating both amplitude and angular increments on a fixed winding sector
leaves two scalar likelihoods and the mass of the damaged coordinates. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

def crossoverArcCompanionDefectSector {l : ℕ} (ρ : ℝ) (D : Finset (Fin (l+1)))
    (k : ℕ) (a g : Fin (l+1) → ℂ) (w gauge : ℂ) (m : ℤ) : (Fin l → ℝ × ℝ) → ℝ≥0∞ :=
  let s := 2*Real.pi*(m:ℝ)
  (crossoverPinnedRankOneDefectSet s ρ D).indicator fun v ↦
    crossoverArcCompanionAbsoluteDensity k (Prod.fst ∘ crossoverPinnedScalarPair s v)
      (Prod.snd ∘ crossoverPinnedScalarPair s v) a g w gauge

theorem exists_lintegral_crossoverArcCompanionDefectSector_le :
    ∃ ε δ r A C₀ K C H c α : ℝ, 0<ε ∧ 0<δ ∧ 0<r ∧ r<1 ∧ 0<A ∧ 0<C₀ ∧
      0<K ∧ 0<C ∧ 1≤H ∧ 0<c ∧ c≤1 ∧ 0<α ∧ ∃ N : ℕ, ∀ k≥N, ∀ l : ℕ, 3≤l+1 →
      ∀ ρ ∈ Icc 0 ε, ∀ (D : Finset (Fin (l+1))) (m : ℤ)
        (a g : Fin (l+1) → ℂ) (w gauge : ℂ) (B Q : ℝ),
      let L := ((l+1:ℕ):ℝ)
      let W := (k+1:ℝ)
      let E := insert (Fin.last l) D
      let S := crossoverRegularScalarEdges E
      let F₀ := ginibreAdjacentSumOn S (finRotate (l+1)) (crossoverPositiveScalarRemainder 0 ∘ ginibreEuclideanClip ρ)
      let F₁ := ginibreAdjacentSumOn S (finRotate (l+1)) (crossoverCompactScalarRemainder 0 ∘ ginibreEuclideanClip ρ)
      C≤α*W → (∀ i, ‖g i‖≤1) → (∀ i, ‖a i‖≤B) → (∀ i, ‖a i+w*g i‖^2≤Q) → Q≤δ →
      (∫⁻ v,crossoverArcCompanionDefectSector ρ D k a g w gauge m v) ≤
        ENNReal.ofReal (A*L^2*‖(ginibreFlatAugmentedSiteEdge (l+1) 0).det‖*(H*L)^(6*E.card)*
          (crossoverRadialGammaConstant k W 0)^(l+1)*‖Complex.exp gauge‖^2*
          Real.exp (crossoverArcDefectSourceCost k a g w B Q C₀ K r))*
        (crossoverRetainedScalarLikelihood 0 c W C (-W) E F₀ *
          crossoverRetainedScalarLikelihood 0 c W C W E F₁ *
          crossoverDroppedDefectCoordinateMass D (Fin.last l) (α*W) C ρ) := by
  obtain ⟨ε₀,δ,r,A,C₀,K,C,H,c,α,hε₀,hδ,hr,hr',hA,hC₀,hK,hC,hH,hc,hc₁,hα,N,hPointwise⟩ :=
    exists_crossoverArcCompanionAbsoluteDensity_le
  refine ⟨ε₀,δ,r,A,C₀,K,C,H,c,α,hε₀,hδ,hr,hr',hA,hC₀,hK,hC,hH,hc,hc₁,hα,N,?_⟩
  intro k hk l hl ε hε D m a g₀ w₀ gauge B Q L W E S F₀ F₁ hWidth hg ha hq hQ
  let s := 2*Real.pi*(m:ℝ)
  let M := ENNReal.ofReal (A*L^2*‖(ginibreFlatAugmentedSiteEdge (l+1) 0).det‖*(H*L)^(6*E.card)*
    (crossoverRadialGammaConstant k W 0)^(l+1)*‖Complex.exp gauge‖^2*
    Real.exp (crossoverArcDefectSourceCost k a g₀ w₀ B Q C₀ K r))
  let V₀ := crossoverRetainedScalarExponent 0 c W C (-W) E F₀
  let V₁ := crossoverRetainedScalarExponent 0 c W C W E F₁
  let L₀ := fun x ↦ ENNReal.ofReal (Real.exp (V₀ x))
  let L₁ := fun x ↦ ENNReal.ofReal (Real.exp (V₁ x))
  let R := crossoverArcCompanionDefectSector ε D k a g₀ w₀ gauge m
  let F (v : Fin l→ℝ×ℝ) := crossoverArcCompanionAbsoluteDensity k
    (Prod.fst ∘ crossoverPinnedScalarPair s v) (Prod.snd ∘ crossoverPinnedScalarPair s v) a g₀ w₀ gauge
  have hR (v : Fin l→ℝ×ℝ) : R v=(crossoverPinnedRankOneDefectSet s ε D).indicator F v := rfl
  let p := Fin.last l
  have hW : 0 < W := by unfold W; positivity
  have hF₀ : Measurable F₀ := by
    exact Finset.measurable_fun_sum _ fun _ _ ↦
      (measurable_crossoverPositiveScalarRemainder 0).comp
        ((contDiff_ginibreEuclideanClip ε).continuous.measurable.comp (ginibreAdjacentCoordinateMap _ _).continuous.measurable)
  have hF₁ : Measurable F₁ := by
    exact Finset.measurable_fun_sum _ fun _ _ ↦
      (measurable_crossoverCompactScalarRemainder 0).comp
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
      have hGood (i : Fin (l+1)) (hi : i ∉ E) : |b i| ≤ ε ∧ |y i| ≤ ε :=
        hz.1 i (fun h ↦ hi (Finset.mem_insert_of_mem h))
      have h := hPointwise k hk l hl ε hε.2 E x₀ y a g₀ w₀ gauge B Q
      dsimp only at h
      rw [hb] at h
      have h' := h hGood hz.2.2 hg ha hq hQ
      change crossoverArcCompanionAbsoluteDensity k b y a g₀ w₀ gauge ≤
        M*ENNReal.ofReal (Real.exp (V₀ (fun i ↦ b i.val)+V₁ (fun i ↦ y i.val)+
          ∑ i ∈ E, (g (b i)+g (y i)))) at h'
      rw [hR,indicator_of_mem hz]
      refine h'.trans_eq ?_
      have hBad (i : D.erase p) : u.1 i = v i.val := crossoverPinnedDefectSplit_pair_bad s D z i
      have hReg (i : {i : Fin (l+1) // i ∉ E}) : u.2 i = v i.val := crossoverPinnedDefectSplit_pair_good s D z i
      have hE : E = insert p (D.erase p) := by ext i; simp [E,p]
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
  change (∫⁻ z, R z) ≤ M*(crossoverRetainedScalarLikelihood 0 c W C (-W) E F₀ *
    crossoverRetainedScalarLikelihood 0 c W C W E F₁ *
    crossoverDroppedDefectCoordinateMass D (Fin.last l) (α*W) C ε)
  exact hInt.trans_eq (by ac_rfl)

end NHBandPoisson
