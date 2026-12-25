module

public import NHBandPoisson.CrossoverArcCompanionDefectSector
public import NHBandPoisson.CrossoverRankOneMixedPhysicalRegularBound
public import NHBandPoisson.CrossoverRankOneDefectSetLimit

/-! Finite bound for each spatial companion sector in the centered flat units. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

theorem exists_crossoverArcCompanionDefectSector_bounded :
    ∃ ε δ r A C₀ K C H c α C₁ : ℝ, 0<ε ∧ 0<δ ∧ 0<r ∧ r<1 ∧ 0<A ∧ 0<C₀ ∧
      0<K ∧ 0<C ∧ 1≤H ∧ 0<c ∧ c≤1 ∧ 0<α ∧ 0<C₁ ∧ ∃ N : ℕ, ∀ k≥N, ∀ l : ℕ, 3≤l+1 →
      ∀ ρ ∈ Ioc 0 ε, ∀ (D : Finset (Fin (l+1))) (m : ℤ)
        (a g : Fin (l+1) → ℂ) (w gauge : ℂ) (B Q : ℝ),
      let L := ((l+1:ℕ):ℝ)
      let W := (k+1:ℝ)
      let Y := ∫⁻ v,crossoverArcCompanionDefectSector ρ D k a g w gauge m v
      C≤α*W → 4*C≤Real.sqrt W → 2≤min (1/9) c*Real.sqrt W →
      (∀ i, ‖g i‖≤1) → (∀ i, ‖a i‖≤B) → (∀ i, ‖a i+w*g i‖^2≤Q) → Q≤δ →
      Y≠⊤ ∧ Y.toReal ≤ crossoverRankOneMixedPhysicalScale l k 0 0*
        (A*‖Complex.exp gauge‖^2*Real.exp (crossoverArcDefectSourceCost k a g w B Q C₀ K r))*
        ((H*L)^6)^(D.card+1)*crossoverScalarDefectMajorant (l+1) 0 W ρ 1 c α C C₁ D.card := by
  obtain ⟨ε₀,δ,r,A,C₀,K,C,H,c,α,hε₀,hδ,hr,hr',hA,hC₀,hK,hC,hH,hc,hc₁,hα,N,hSector⟩ :=
    exists_lintegral_crossoverArcCompanionDefectSector_le
  obtain ⟨ε₁,C₁,hε₁,hC₁,H₁⟩ :=
    exists_crossoverScalarTwoEnergyDefectLikelihood_finite_normalized_le (δ:=1) zero_lt_one le_rfl hc hc₁ hα
      (show (0:ℝ)<1 by norm_num) hC.le
  refine ⟨min ε₀ ε₁,δ,r,A,C₀,K,C,H,c,α,C₁,lt_min hε₀ hε₁,hδ,hr,hr',hA,hC₀,hK,hC,hH,hc,hc₁,hα,hC₁,N,?_⟩
  intro k hk l hl ε hε D m a g w gauge B Q L W Y hαW hWide hWide' hg ha hq hQ
  let E := insert (Fin.last l) D
  let S := crossoverRegularScalarEdges E
  let e := finRotate (l+1)
  let F₀ := ginibreAdjacentSumOn S e (crossoverPositiveScalarRemainder 0 ∘ ginibreEuclideanClip ε)
  let F₁ := ginibreAdjacentSumOn S e (crossoverCompactScalarRemainder 0 ∘ ginibreEuclideanClip ε)
  let U := crossoverRetainedScalarLikelihood 0 c W C (-W) E F₀ *
    crossoverRetainedScalarLikelihood 0 c W C W E F₁ *
    crossoverDroppedDefectCoordinateMass D (Fin.last l) (α*W) C ε
  let F := ‖(ginibreFlatAugmentedSiteEdge (l+1) 0).det‖
  let G := (crossoverRadialGammaConstant k W 0)^(l+1)
  let Z₀ := ginibreScalarTangentPartition l 0 W
  let Z₁ := ginibreScalarTangentPartition l 0 W
  let T := ‖Complex.exp gauge‖^2*Real.exp (crossoverArcDefectSourceCost k a g w B Q C₀ K r)
  let M := A*L^2*F*(H*L)^(6*E.card)*G*T
  let P := crossoverScalarDefectMajorant (l+1) 0 W ε 1 c α C C₁ D.card
  have hW : 1≤W := by unfold W; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hw : 0<W := zero_lt_one.trans_le hW
  have he (i : Fin (l+1)) : e.symm i ≠ i := fun h ↦
    finRotate_ne_self hl i (by simpa only [e,Equiv.apply_symm_apply] using (congrArg e h).symm)
  have hS (i : Fin (l+1)) (hi : i∈S) : i∉E ∧ e.symm i∉E := (Finset.mem_filter.mp hi).2.symm
  have hY : Y≤ENNReal.ofReal M*U :=
    (hSector k hk l hl ε ⟨hε.1.le,hε.2.trans (min_le_left _ _)⟩ D m a g w gauge B Q hαW hg ha hq hQ).trans_eq
      (by unfold M T; congr 2; ring)
  have hbulk : (0:ℝ) ≤ 1-1 := by norm_num
  obtain ⟨hUtop,hU⟩ := H₁ e he (q:=0) (q':=0) le_rfl hbulk le_rfl hbulk hW hαW
    hWide hWide' hε.1 (hε.2.trans (min_le_right _ _)) D (Fin.last l) S hS (-W) W
    (by rw [abs_neg,abs_of_nonneg hw.le,one_mul]) (by rw [abs_of_nonneg hw.le,one_mul])
  change U≠⊤ at hUtop
  rw [← ginibreScalarTangentPartition_eq_lintegral_free l 0 W,max_self] at hU
  change U.toReal/(Z₀.toReal*Z₁.toReal)≤P at hU
  obtain ⟨hZ,hZ'⟩ := lintegral_crossoverPinnedGaussian_ne_zero_top (q:=0) le_rfl
    (δ:=1) zero_lt_one le_rfl hbulk hw l
  have hzv : 0<Z₀.toReal*Z₁.toReal := by
    unfold Z₀ Z₁
    rw [ginibreScalarTangentPartition_eq_lintegral_free]
    exact mul_pos (ENNReal.toReal_pos hZ hZ') (ENNReal.toReal_pos hZ hZ')
  have hG : 0≤G := by unfold G crossoverRadialGammaConstant; positivity
  have hH₀ : 0≤H := zero_le_one.trans hH
  have hL : 1≤L := by unfold L; exact_mod_cast Nat.succ_le_succ (Nat.zero_le l)
  have hKL : 1≤H*L := one_le_mul_of_one_le_of_one_le hH hL
  have hM : 0≤M := by unfold M F T; positivity
  have hTop : ENNReal.ofReal M*U≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hUtop
  refine ⟨ne_top_of_le_ne_top hTop hY,?_⟩
  have hY' := ENNReal.toReal_mono hTop hY
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hM] at hY'
  have hU' := (div_le_iff₀ hzv).mp hU
  have hCard : (H*L)^(6*E.card)≤((H*L)^6)^(D.card+1) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hKL (Nat.mul_le_mul_left _ (Finset.card_insert_le _ _))
  refine hY'.trans ?_
  calc
    _ ≤ A*L^2*F*((H*L)^6)^(D.card+1)*G*T*(P*(Z₀.toReal*Z₁.toReal)) := by
      unfold M
      have hT : 0≤T := by unfold T; positivity
      gcongr
    _ = _ := by
      unfold crossoverRankOneMixedPhysicalScale F G Z₀ Z₁ T W L
      simp only [norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0)]
      ring

end NHBandPoisson
