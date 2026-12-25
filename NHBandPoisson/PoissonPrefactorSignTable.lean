module

public import NHBandPoisson.PoissonPrefactorSignWindow

/-! Fixed-window drift for a single feasible table. First choose the
window to control the two pair means. Then shrink the neighborhood to
control the two local log slopes. Reflection cancels the frozen part. -/

@[expose] public noncomputable section

open Filter Set

namespace NHBandPoisson

theorem exists_probeBranch_tableScore_fixed {Q D C τ : ℝ}
    (hQ₀ : 0≤Q) (hQ₁ : Q<1) (hD : 0≤D) (hC : 0≤C) (hτ : 0<τ) :
    ∃ k : ℕ, ∃ ε>0, ε≤(1-Q)/2 ∧ ∀ W : ℕ,
      ∀ q∈Icc 0 Q, ∀ m : ℕ, ∀ (branch : Bool) (r : Fin (m+2)) (i j : Fin m),
      i.succ=j.castSucc →
      (∀ b : Fin m, b=i ∨ b=j → b.succ.castSucc ≠ r) →
      (∀ b : Fin m, b=i ∨ b=j → k≤b.val ∧ b.val+k<m) →
      ∀ y : Fin (m+1) → ℝ, (∀ e,|y e|≤D) → ∀ x : KernelFullTable (m+1),
      (∀ b : Fin m, b=i ∨ b=j →
        |(growingDensityPinnedTableCapacity W r x.1 b.succ.castSucc:ℝ)/(W:ℝ)-(1-q)|≤ε ∧
        |y b.castSucc|≤ε ∧ |y b.succ|≤ε) →
      (∀ b : Fin m, b=i ∨ b=j → ∀ u : Fin m, u.val ≤ b.val+k → b.val ≤ u.val+k → ∀ l r₀,
        |probeBranchInteriorTransfer branch W r q y x u l r₀-kernelReferenceTransfer q l r₀|≤
          C*ε*kernelReferenceTransfer q l r₀) →
      |growingDensityPinnedFixedTableScoreNumerator W r branch q y x i.succ|≤
        τ*growingDensityPinnedFixedTableBranchMass W r branch q y x := by
  obtain ⟨k,p,hp,hMean⟩ := exists_probeBranchPairMean_fixed hQ₀ hQ₁ hD hC
    (by positivity : 0<τ/4)
  obtain ⟨J,hJ,hSlope⟩ := exists_growingDensityInteriorUnitLogSlope_close hQ₀ hQ₁
  let ε := min p (min ((1-Q)/2) (τ/(4*(J+1))))
  have hε : 0<ε := by unfold ε; have := sub_pos.mpr hQ₁; positivity
  have he : ε≤(1-Q)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hs : ε≤τ/(4*(J+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hAdd : 2*J*ε+τ/2≤τ := by
    nlinarith only [(le_div_iff₀ (by positivity : 0<4*(J+1))).mp hs,hε]
  refine ⟨k,ε,hε,he,?_⟩
  intro W q hq m branch r i j hij hOff hPadding y hy x hLocal hTransfer
  have hq' : q<1 := hq.2.trans_lt hQ₁
  have ht (b : Fin m) (hb : b=i ∨ b=j) (u : Fin m)
      (h₁ : u.val≤b.val+k) (h₂ : b.val≤u.val+k) (l r₀ : Fin 2) :
      |probeBranchInteriorTransfer branch W r q y x u l r₀-kernelReferenceTransfer q l r₀|≤
        C*p*kernelReferenceTransfer q l r₀ :=
    (hTransfer b hb u h₁ h₂ l r₀).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hC) (kernelReferenceTransfer_pos hq.1 hq' _ _).le)
  let z := probeBranchSignWeight branch W r q y x
  let Z := ∑ s,z s
  let H := probeBranchCommonFactor branch W r q x
  let S (s : Fin (m+1) → Fin 2) :=
    growingDensityPinnedFixedSignTableScore W r branch (kernelPathSignEquiv (m+1) s) q y x i.succ
  let f (left : Bool) := growingDensityInteriorUnitLogSlope q (1-q) 0 0 left
  let F (s : Fin (m+1) → Fin 2) := f false (s i.castSucc) (s i.succ)+f true (s j.castSucc) (s j.succ)
  have hB (left : Bool) (l r₀ : Fin 2) : |f left l r₀|≤7 :=
    abs_growingDensityInteriorUnitLogSlope_le_seven q (1-q) 0 0 hq.1 (sub_nonneg.mpr hq'.le) left l r₀
  have hS (s : Fin (m+1) → Fin 2) : |S s-F s|≤2*J*ε := by
    have hPair (b : Fin m) (hb : b=i ∨ b=j) (left : Bool) :
        |growingDensityPinnedRowLogScore W r branch (growingDensityPinnedTableCapacity W r x.1)
          q y (kernelPathSignEquiv (m+1) s) (growingDensityInteriorDerivativeEdge b left) b.succ.castSucc-
          f left (s b.castSucc) (s b.succ)|≤J*ε := by
      rw [probeBranch_row_off branch r q y x b left s (hOff b hb)]
      obtain ⟨hCap,hx,hy⟩ := hLocal b hb
      exact hSlope q hq ε hε.le he _ _ _ hCap hx hy _ _ _
    have h₁ := hPair i (Or.inl rfl) false
    have h₂ := hPair j (Or.inr rfl) true
    simp only [growingDensityInteriorDerivativeEdge,Bool.false_eq_true,ite_false,ite_true] at h₁ h₂
    rw [← hij] at h₂
    have hj : j.succ.castSucc=i.succ.succ := by rw [← Fin.succ_castSucc,← hij]
    rw [hj] at h₂
    unfold S F growingDensityPinnedFixedSignTableScore
    rw [add_sub_add_comm,← hij]
    exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  obtain ⟨hL,hR,hT⟩ := probeBranchSignFactors_nonneg branch r q D hq.1 hq'.le hD y hy x
  have hz (s : Fin (m+1) → Fin 2) : 0≤z s := by
    unfold z probeBranchSignWeight growingDensityTransferSignWeight
    exact mul_nonneg (mul_nonneg (hL _) (Finset.prod_nonneg fun u _ ↦ hT u _ _)) (hR _)
  have hZ : 0≤Z := Finset.sum_nonneg fun s _ ↦ hz s
  have hH : 0≤H := by
    unfold H probeBranchCommonFactor growingDensityPinnedReferenceBranchFactor
      growingDensityPinnedTableReferenceWeight kernelReferenceTableProduct
    have hq₀ : 0≤q := hq.1
    apply mul_nonneg _ (by split <;> positivity)
    exact Finset.prod_nonneg fun b _ ↦ mul_nonneg (by unfold kernelPoissonWeight; positivity)
      (kernelMultinomialWeight_nonneg _ _)
  have hWeighted : |∑ s,z s*S s|≤τ*Z := by
    rcases hZ.eq_or_lt with hZero|hPos
    · have hZero' (s : Fin (m+1) → Fin 2) : z s=0 :=
        le_antisymm ((Finset.single_le_sum (fun j _ ↦ hz j) (Finset.mem_univ s)).trans_eq hZero.symm) (hz s)
      simp [hZero',← hZero]
    · have hMean' (b : Fin m) (hb : b=i ∨ b=j) (left : Bool) :=
        hMean W q hq m branch r b (hPadding b hb).1 (hPadding b hb).2 y hy x (ht b hb) hPos (f left) (hB left)
      have h₁ := hMean' i (Or.inl rfl) false
      have h₂ := hMean' j (Or.inr rfl) true
      have hCancel := growingDensityFrozenInteriorUnitPerronScores_add_zero hq.1 hq'
      have hFrozen : |(∑ s,z s*F s)/Z|≤τ/2 := by
        change growingDensityPerronPairExpectation q (f true)+growingDensityPerronPairExpectation q (f false)=0 at hCancel
        have hF : (∑ s,z s*F s)/Z =
            (probeBranchPairMean branch W r q y x i (f false)-growingDensityPerronPairExpectation q (f false))+
            (probeBranchPairMean branch W r q y x j (f true)-growingDensityPerronPairExpectation q (f true)) := by
          unfold F
          simp_rw [mul_add,Finset.sum_add_distrib,add_div]
          change probeBranchPairMean branch W r q y x i (f false)+
            probeBranchPairMean branch W r q y x j (f true)=_
          linarith only [hCancel]
        rw [hF]
        exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
      have hF : |∑ s,z s*F s|≤(τ/2)*Z := by
        rw [abs_div,abs_of_pos hPos] at hFrozen
        exact (div_le_iff₀ hPos).mp hFrozen
      have hSF : |(∑ s,z s*S s)-(∑ s,z s*F s)|≤(2*J*ε)*Z := by
        unfold Z
        rw [← Finset.sum_sub_distrib,Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        apply Finset.sum_le_sum
        intro s _
        rw [← mul_sub,abs_mul,abs_of_nonneg (hz s),mul_comm (2*J*ε)]
        exact mul_le_mul_of_nonneg_left (hS s) (hz s)
      calc
        _ ≤ |(∑ s,z s*S s)-(∑ s,z s*F s)|+|∑ s,z s*F s| := by
          simpa only [sub_add_cancel] using (abs_add_le ((∑ s,z s*S s)-(∑ s,z s*F s)) (∑ s,z s*F s))
        _ ≤ (2*J*ε)*Z+(τ/2)*Z := add_le_add hSF hF
        _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hAdd hZ
  unfold growingDensityPinnedFixedTableScoreNumerator
  rw [← Fintype.sum_equiv (kernelPathSignEquiv (m+1)) _ _ (fun _ ↦ rfl)]
  simp_rw [probeBranchTableWeight_eq_signWeight,mul_assoc,← Finset.mul_sum]
  rw [probeBranch_mass_eq]
  change |H*(∑ s,z s*S s)|≤τ*(H*Z)
  rw [abs_mul,abs_of_nonneg hH]
  exact (mul_le_mul_of_nonneg_left hWeighted hH).trans_eq (by ring)

end NHBandPoisson

