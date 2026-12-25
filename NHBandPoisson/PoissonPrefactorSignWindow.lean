module

public import NHBandPoisson.PoissonBranchMean

/-! Appendix B.4, fixed sign windows. The width in the Perron estimate
is an auxiliary integer. Choose it once for the desired accuracy and
then apply the resulting estimate to transfers of any actual width. -/

@[expose] public noncomputable section

open Filter Set

namespace NHBandPoisson

theorem exists_probeBranchPairMean_fixed {Q D C τ : ℝ} (hQ₀ : 0≤Q) (hQ₁ : Q<1)
    (hD : 0≤D) (hC : 0≤C) (hτ : 0<τ) :
    ∃ k : ℕ, ∃ p>0, ∀ W : ℕ, ∀ q∈Icc 0 Q, ∀ m : ℕ,
      ∀ (branch : Bool) (r : Fin (m+2)) (a : Fin m), k≤a.val → a.val+k<m →
      ∀ y : Fin (m+1) → ℝ, (∀ e,|y e|≤D) → ∀ x : KernelFullTable (m+1),
      (∀ u : Fin m, u.val≤a.val+k → a.val≤u.val+k → ∀ i j,
        |probeBranchInteriorTransfer branch W r q y x u i j-kernelReferenceTransfer q i j| ≤
          C*p*kernelReferenceTransfer q i j) →
      (0<∑ s,probeBranchSignWeight branch W r q y x s) →
      ∀ f : Fin 2 → Fin 2 → ℝ, (∀ i j,|f i j|≤7) →
      |probeBranchPairMean branch W r q y x a f-growingDensityPerronPairExpectation q f|≤τ := by
  obtain ⟨a,_,hFull⟩ := exists_growingDensity_fullSignWindow_widthRate hQ₀ hQ₁
  have ht := ((tendsto_rpow_neg_atTop (show (0:ℝ)<1/40 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (20*7:ℝ)
  rw [mul_zero] at ht
  obtain ⟨N,hN,hFull,hsmall⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((hFull C hC).and (ht.eventually_le_const hτ))).exists
  let k := growingDensitySignWindowPadding a N
  let p := (N:ℝ)^(-(1:ℝ)/20)
  have hp : 0<p := by unfold p; positivity
  refine ⟨k,p,hp,?_⟩
  intro W q hq m branch r i hiL hiR y hy x hTransfer hMass f hf
  have hRun (m l b : ℕ) (hm : m=(l+k)+(k+b+1))
      (r : Fin (m+2)) (i : Fin m) (hi : i.val=l+k)
      (y : Fin (m+1) → ℝ) (hy : ∀ e,|y e|≤D) (x : KernelFullTable (m+1))
      (hT : ∀ u : Fin m, u.val ≤ i.val+k → i.val≤u.val+k → ∀ a b,
        |probeBranchInteriorTransfer branch W r q y x u a b-kernelReferenceTransfer q a b|≤
          C*p*kernelReferenceTransfer q a b)
      (hZ : 0<∑ s,probeBranchSignWeight branch W r q y x s) :
      |probeBranchPairMean branch W r q y x i f-growingDensityPerronPairExpectation q f|≤τ := by
    subst m
    have hMid : i=growingDensitySignWindowMiddle (l+k) (k+b) := Fin.ext hi
    subst i
    let T := probeBranchInteriorTransfer branch W r q y x
    let L := probeBranchStart branch W r q y x
    let R := probeBranchEnd branch W r q y x
    obtain ⟨hL,hR,hT₀⟩ := probeBranchSignFactors_nonneg branch r q D
      hq.1 (hq.2.trans hQ₁.le) hD y hy x
    obtain ⟨A₀,A,F,C₀,hSplit,hSlice,hPre,hPost⟩ :=
      growingDensity_exists_signWindow_split (l:=l) (k:=k) (r:=b) T
    change 0<∑ s,growingDensityTransferSignWeight L R T s at hZ
    change |growingDensitySignWindowExpectation L R T f-growingDensityPerronPairExpectation q f|≤_
    rw [← hSplit] at hZ ⊢
    refine (hFull q hq l b A₀ C₀ (fun o i j ↦ hPre o i j (fun u ↦ hT₀ u i j))
      (fun o i j ↦ hPost o i j (fun u ↦ hT₀ u i j)) L R hL hR A
      (T (growingDensitySignWindowMiddle (l+k) (k+b))) F ?_ hZ f 7 hf).trans ?_
    · intro u a b₀
      rw [hSlice]
      apply hT
      · change l+u.val≤l+k+k
        have := u.isLt
        omega
      · change l+k≤l+u.val+k
        omega
    · simpa only [Function.comp_apply,neg_div] using hsmall
  let l := i.val-k
  let b := m-(i.val+k+1)
  exact hRun m l b (by unfold l b; omega) r i (by unfold l; omega) y hy x hTransfer hMass

end NHBandPoisson
