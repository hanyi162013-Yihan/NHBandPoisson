module

public import NHBandPoisson.CrossoverPinnedRankOneMixedDefect
public import NHBandPoisson.CrossoverRankOneMixedPhysicalRegularBound
public import NHBandPoisson.CrossoverRankOneDefectSetLimit

/-! Normalize the damaged-sector integral by the same flat units
as the regular part. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 2700000 in
theorem exists_crossoverPinnedRankOneMixedDefect_bounded {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ ε₀ d r A B C₀ C K c α C₁ : ℝ, 0<ε₀ ∧ 0<d ∧ 0<r ∧ r<1 ∧
      0<A ∧ 0<B ∧ 0<C₀ ∧ 0<C ∧ 1≤K ∧ 0<c ∧ c≤1 ∧ 0<α ∧ 0<C₁ ∧ ∃ N : ℕ,
      ∀ k≥N, ∀ l : ℕ, 3≤l+1 → ∀ a z : ℂ, δ≤1-‖a‖^2 → δ≤1-‖z‖^2 →
      |‖z‖^2-‖a‖^2|≤d → ∀ ε ∈ Ioc 0 ε₀, ∀ (D : Finset (Fin (l+1))) (m : ℤ),
      let X := Fin 1×Fin 1
      let I := X×Fin l
      let s := 2*Real.pi*(m:ℝ)
      let b (v : Fin l→ℝ×ℝ) := Prod.fst ∘ crossoverPinnedScalarPair s v
      ∀ Q : (Fin l→ℝ×ℝ)→Matrix (I⊕X) I ℂ,
      (∀ v, Matrix.fromCols (Q v) (ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame (b v))*
        ginibreCycleNormalColumns l)∈Matrix.unitaryGroup (I⊕X) ℂ) →
      let L := ((l+1:ℕ):ℝ)
      let W := (k+1:ℝ)
      C≤α*W → 4*C≤Real.sqrt W → 2≤min (δ/9) c*Real.sqrt W →
      let Y := ∫⁻ v,crossoverPinnedRankOneMixedDefectDensity ε D k a z m Q v
      let q := ‖a‖^2
      let q' := ‖z‖^2
      Y≠⊤ ∧ Y.toReal≤
        crossoverRankOneMixedPhysicalScale l k a z*
        (A*Real.exp (C₀*L*(|q'-q|+r^(k+1))+B*L*‖z-a‖))*
        ((K*L)^6)^(D.card+1)*
        crossoverScalarDefectMajorant (l+1) (max q q') W ε δ c α C C₁ D.card := by
  obtain ⟨ε₀,d,r,A,B,C₀,C,K,c,α,hε₀,hd,hr,hr',hA,hB,hC₀,hC,hK,hc,hc₁,hα,N,H⟩ :=
    exists_lintegral_crossoverPinnedRankOneMixedDefectDensity_le hδ hδ₁
  obtain ⟨ε₁,C₁,hε₁,hC₁,H₁⟩ :=
    exists_crossoverScalarTwoEnergyDefectLikelihood_finite_normalized_le hδ hδ₁ hc hc₁ hα
      (show (0:ℝ)<1 by norm_num) hC.le
  refine ⟨min ε₀ ε₁,d,r,A,B,C₀,C,K,c,α,C₁,lt_min hε₀ hε₁,hd,hr,hr',hA,hB,hC₀,hC,hK,hc,hc₁,hα,hC₁,N,?_⟩
  intro k hk l hl a z ha hz hGap ε hε D m X I s b Q hQ L W hαW hWide hWide' Y q q'
  let E := insert (Fin.last l) D
  let S := crossoverRegularScalarEdges E
  let e := finRotate (l+1)
  let F₀ := ginibreAdjacentSumOn S e (crossoverPositiveScalarRemainder q ∘ ginibreEuclideanClip ε)
  let F₁ := ginibreAdjacentSumOn S e (crossoverCompactScalarRemainder q' ∘ ginibreEuclideanClip ε)
  let U := crossoverRetainedScalarLikelihood q c W C (-W) E F₀ *
    crossoverRetainedScalarLikelihood q' c W C W E F₁ *
    crossoverDroppedDefectCoordinateMass D (Fin.last l) (α*W) C ε
  let F := ‖(ginibreFlatAugmentedSiteEdge (l+1) a).det‖
  let G := (crossoverRadialGammaConstant k W q')^(l+1)
  let Z₀ := ginibreScalarTangentPartition l q W
  let Z₁ := ginibreScalarTangentPartition l q' W
  let T := Real.exp (C₀*L*(|q'-q|+r^(k+1))+B*L*‖z-a‖)
  let M := A*L^2*F*(K*L)^(6*E.card)*G*T
  let P := crossoverScalarDefectMajorant (l+1) (max q q') W ε δ c α C C₁ D.card
  have hW : 1≤W := by unfold W; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hw : 0<W := zero_lt_one.trans_le hW
  have hq : q≤1-δ := by unfold q; linarith only [ha]
  have hq' : q'≤1-δ := by unfold q'; linarith only [hz]
  have he (i : Fin (l+1)) : e.symm i ≠ i := fun h ↦
    finRotate_ne_self hl i (by simpa only [e,Equiv.apply_symm_apply] using (congrArg e h).symm)
  have hS (i : Fin (l+1)) (hi : i∈S) : i∉E ∧ e.symm i∉E := (Finset.mem_filter.mp hi).2.symm
  have hY : Y≤ENNReal.ofReal M*U :=
    H k hk l hl a z ha hz hGap ε ⟨hε.1.le,hε.2.trans (min_le_left _ _)⟩ D m Q hQ hαW
  obtain ⟨hUtop,hU⟩ := H₁ e he (sq_nonneg ‖a‖) hq (sq_nonneg ‖z‖) hq' hW hαW
    hWide hWide' hε.1 (hε.2.trans (min_le_right _ _)) D (Fin.last l) S hS (-W) W
    (by rw [abs_neg,abs_of_nonneg hw.le,one_mul]) (by rw [abs_of_nonneg hw.le,one_mul])
  change U≠⊤ at hUtop
  rw [← ginibreScalarTangentPartition_eq_lintegral_free l (‖a‖^2) W,
    ← ginibreScalarTangentPartition_eq_lintegral_free l (‖z‖^2) W] at hU
  change U.toReal/(Z₀.toReal*Z₁.toReal)≤P at hU
  obtain ⟨hZ₀,hZ₀'⟩ := lintegral_crossoverPinnedGaussian_ne_zero_top (sq_nonneg ‖a‖) hδ hδ₁ hq hw l
  obtain ⟨hZ₁,hZ₁'⟩ := lintegral_crossoverPinnedGaussian_ne_zero_top (sq_nonneg ‖z‖) hδ hδ₁ hq' hw l
  have hzv : 0<Z₀.toReal*Z₁.toReal := by
    unfold Z₀ Z₁
    rw [ginibreScalarTangentPartition_eq_lintegral_free,ginibreScalarTangentPartition_eq_lintegral_free]
    exact mul_pos (ENNReal.toReal_pos hZ₀ hZ₀') (ENNReal.toReal_pos hZ₁ hZ₁')
  have hG : 0≤G := by unfold G crossoverRadialGammaConstant; positivity
  have hK₀ : 0≤K := zero_le_one.trans hK
  have hL : 1≤L := by unfold L; exact_mod_cast Nat.succ_le_succ (Nat.zero_le l)
  have hKL : 1≤K*L := one_le_mul_of_one_le_of_one_le hK hL
  have hM : 0≤M := by unfold M F T; positivity
  have hTop : ENNReal.ofReal M*U≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hUtop
  refine ⟨ne_top_of_le_ne_top hTop hY,?_⟩
  have hY' := ENNReal.toReal_mono hTop hY
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hM] at hY'
  have hU' := (div_le_iff₀ hzv).mp hU
  have hCard : (K*L)^(6*E.card)≤((K*L)^6)^(D.card+1) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hKL (Nat.mul_le_mul_left _ (Finset.card_insert_le _ _))
  refine hY'.trans ?_
  calc
    _ ≤ A*L^2*F*((K*L)^6)^(D.card+1)*G*T*(P*(Z₀.toReal*Z₁.toReal)) := by
      unfold M
      have hT : 0≤T := Real.exp_nonneg _
      gcongr
    _ = _ := by unfold crossoverRankOneMixedPhysicalScale q q'; ring

end NHBandPoisson
