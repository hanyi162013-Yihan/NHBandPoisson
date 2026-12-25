module

public import NHBandPoisson.PoissonBranchTransfer

/-! Both branches have the same limiting pair means away from the deleted row.
Reflection cancels the two limiting contributions to a bond score. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


theorem probeBranch_row_off {m : ℕ} (branch : Bool) (r : Fin (m+2))
    (q : ℝ) (y : Fin (m+1) → ℝ) (x : KernelFullTable (m+1))
    (a : Fin m) (left : Bool) (s : Fin (m+1) → Fin 2) (ha : a.succ.castSucc ≠ r) :
    growingDensityPinnedRowLogScore W r branch (growingDensityPinnedTableCapacity W r x.1)
      q y (kernelPathSignEquiv (m+1) s) (growingDensityInteriorDerivativeEdge a left) a.succ.castSucc =
      growingDensityInteriorUnitLogSlope q
        ((growingDensityPinnedTableCapacity W r x.1 a.succ.castSucc:ℝ)/W)
        (y a.castSucc) (y a.succ) left (s a.castSucc) (s a.succ) := by
  rw [← growingDensityPinnedRowLogScore_eq_interiorUnit]
  simp only [growingDensityPinnedRowLogScore,growingDensityPinnedReferenceBeta,ha,false_and,ite_false]

def probeBranchPairMean {m : ℕ} (branch : Bool) (W : ℕ) (r : Fin (m+2)) (q : ℝ)
    (y : Fin (m+1) → ℝ) (x : KernelFullTable (m+1)) (a : Fin m) (f : Fin 2 → Fin 2 → ℝ) : ℝ :=
  let t := probeBranchSignWeight branch W r q y x
  (∑ s,t s*f (s a.castSucc) (s a.succ))/(∑ s,t s)

theorem exists_probeBranchPairMean_widthRate {Q : ℝ} (hQ₀ : 0≤Q) (hQ₁ : Q<1)
    (D C : ℝ) (hD : 0≤D) (hC : 0≤C) :
    ∃ a>0, ∀ᶠ W : ℕ in atTop,
      let k := growingDensitySignWindowPadding a W
      ∀ q∈Icc 0 Q, ∀ m : ℕ, ∀ (branch : Bool) (r : Fin (m+2)) (a : Fin m),
      k≤a.val → a.val+k<m →
      ∀ y : Fin (m+1) → ℝ, (∀ e,|y e|≤D) → ∀ x : KernelFullTable (m+1),
      (∀ u : Fin m, u.val ≤ a.val+k → a.val ≤ u.val+k → ∀ i j,
        |probeBranchInteriorTransfer branch W r q y x u i j-kernelReferenceTransfer q i j|≤
          C*(W:ℝ)^(-(1:ℝ)/20)*kernelReferenceTransfer q i j) →
      (0<∑ s,probeBranchSignWeight branch W r q y x s) →
      ∀ (f : Fin 2 → Fin 2 → ℝ) (B : ℝ), (∀ i j,|f i j|≤B) →
      |probeBranchPairMean branch W r q y x a f-growingDensityPerronPairExpectation q f|≤
        20*B*(W:ℝ)^(-(1:ℝ)/40) := by
  obtain ⟨a,ha,hFull⟩ := exists_growingDensity_fullSignWindow_widthRate hQ₀ hQ₁
  refine ⟨a,ha,?_⟩
  filter_upwards [hFull C hC] with W hFull
  intro k q hq m branch r i hiL hiR y hy x hTransfer hMass f B hB
  have hRun (m l b : ℕ) (hm : m=(l+k)+(k+b+1))
      (r : Fin (m+2)) (i : Fin m) (hi : i.val=l+k)
      (y : Fin (m+1) → ℝ) (hy : ∀ e,|y e|≤D) (x : KernelFullTable (m+1))
      (hT : ∀ u : Fin m, u.val ≤ i.val+k → i.val ≤ u.val+k → ∀ a b,
        |probeBranchInteriorTransfer branch W r q y x u a b-kernelReferenceTransfer q a b|≤
          C*(W:ℝ)^(-(1:ℝ)/20)*kernelReferenceTransfer q a b)
      (hZ : 0<∑ s,probeBranchSignWeight branch W r q y x s) :
      |probeBranchPairMean branch W r q y x i f-growingDensityPerronPairExpectation q f|≤
        20*B*(W:ℝ)^(-(1:ℝ)/40) := by
    subst m
    have hMid : i=growingDensitySignWindowMiddle (l+k) (k+b) := Fin.ext hi
    subst i
    let T := probeBranchInteriorTransfer branch W r q y x
    let L := probeBranchStart branch W r q y x
    let R := probeBranchEnd branch W r q y x
    obtain ⟨hL,hR,hT₀⟩ := probeBranchSignFactors_nonneg branch r q D
      hq.1 (hq.2.trans hQ₁.le) hD y hy x
    obtain ⟨A₀,A,C,C₀,hSplit,hSlice,hPre,hPost⟩ := growingDensity_exists_signWindow_split (l:=l) (k:=k) (r:=b) T
    change 0<∑ s,growingDensityTransferSignWeight L R T s at hZ
    change |growingDensitySignWindowExpectation L R T f-growingDensityPerronPairExpectation q f|≤_
    rw [← hSplit] at hZ ⊢
    refine hFull q hq l b A₀ C₀ (fun o i j ↦ hPre o i j (fun u ↦ hT₀ u i j))
      (fun o i j ↦ hPost o i j (fun u ↦ hT₀ u i j)) L R hL hR A
      (T (growingDensitySignWindowMiddle (l+k) (k+b))) C ?_ hZ f B hB
    intro u a b₀
    rw [hSlice]
    apply hT
    · change l+u.val≤l+k+k
      have := u.isLt
      omega
    · change l+k≤l+u.val+k
      omega
  let l := i.val-k
  let b := m-(i.val+k+1)
  exact hRun m l b (by unfold l b; omega) r i (by unfold l; omega) y hy x hTransfer hMass

theorem exists_probeBranch_tableScore {Q : ℝ}
    (hQ₀ : 0≤Q) (hQ₁ : Q<1) (D C A : ℝ) (hD : 0≤D) (hC : 0≤C) (hA : 0≤A) :
    ∃ a>0, ∃ K≥0, ∀ᶠ W : ℕ in atTop,
      let k := growingDensitySignWindowPadding a W
      ∀ q∈Icc 0 Q, ∀ m : ℕ, ∀ (branch : Bool) (r : Fin (m+2)) (i j : Fin m),
      i.succ=j.castSucc →
      (∀ b : Fin m, b=i ∨ b=j → b.succ.castSucc ≠ r) →
      (∀ b : Fin m, b=i ∨ b=j → k≤b.val ∧ b.val+k<m) →
      ∀ y : Fin (m+1) → ℝ, (∀ e,|y e|≤D) → ∀ x : KernelFullTable (m+1),
      (∀ b : Fin m, b=i ∨ b=j →
        |(growingDensityPinnedTableCapacity W r x.1 b.succ.castSucc:ℝ)/(W:ℝ)-(1-q)|≤A*(W:ℝ)^(-(1:ℝ)/20) ∧
        |y b.castSucc|≤A*(W:ℝ)^(-(1:ℝ)/20) ∧ |y b.succ|≤A*(W:ℝ)^(-(1:ℝ)/20)) →
      (∀ b : Fin m, b=i ∨ b=j → ∀ u : Fin m, u.val ≤ b.val+k → b.val ≤ u.val+k → ∀ l r₀,
        |probeBranchInteriorTransfer branch W r q y x u l r₀-kernelReferenceTransfer q l r₀|≤
          C*(W:ℝ)^(-(1:ℝ)/20)*kernelReferenceTransfer q l r₀) →
      |growingDensityPinnedFixedTableScoreNumerator W r branch q y x i.succ|≤
        K*(W:ℝ)^(-(1:ℝ)/40)*growingDensityPinnedFixedTableBranchMass W r branch q y x := by
  obtain ⟨a,ha,hMean⟩ := exists_probeBranchPairMean_widthRate hQ₀ hQ₁ D C hD hC
  obtain ⟨J,hJ,hSlope⟩ := exists_growingDensityInteriorUnitLogSlope_close hQ₀ hQ₁
  let δ := 1-Q
  have hδ : 0<δ := sub_pos.mpr hQ₁
  let K := 2*J*A+280
  refine ⟨a,ha,K,by unfold K; positivity,?_⟩
  have hCast : Filter.Tendsto (fun W : ℕ ↦ (W:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hSmall := ((tendsto_rpow_neg_atTop (show (0:ℝ)<1/20 by norm_num)).comp hCast).eventually_le_const
    (show 0<δ/(2*(A+1)) by positivity)
  filter_upwards [hMean,eventually_ge_atTop (1:ℕ),hSmall] with W hMean hW hSmall
  intro k q hq m branch r i j hij hOff hPadding y hy x hLocal hTransfer
  let w : ℝ := W
  let p := w^(-(1:ℝ)/20)
  let t := w^(-(1:ℝ)/40)
  let ε := A*p
  let z := probeBranchSignWeight branch W r q y x
  let Z := ∑ s,z s
  let H := probeBranchCommonFactor branch W r q x
  let S (s : Fin (m+1) → Fin 2) :=
    growingDensityPinnedFixedSignTableScore W r branch (kernelPathSignEquiv (m+1) s) q y x i.succ
  let f (left : Bool) := growingDensityInteriorUnitLogSlope q (1-q) 0 0 left
  let F (s : Fin (m+1) → Fin 2) := f false (s i.castSucc) (s i.succ)+f true (s j.castSucc) (s j.succ)
  have hq₀ : 0≤q := hq.1
  have hq' : q<1 := hq.2.trans_lt hQ₁
  have hw : 1≤w := by unfold w; exact_mod_cast hW
  have hp : 0≤p := by unfold p; positivity
  have he : ε≤δ/2 := by
    have hs : p≤δ/(2*(A+1)) := by simpa only [p,w,Function.comp_apply,neg_div] using hSmall
    have hh := (le_div_iff₀ (show 0<2*(A+1) by positivity)).mp hs
    unfold ε
    nlinarith only [hh,hp]
  have hB (left : Bool) (l r₀ : Fin 2) : |f left l r₀|≤7 :=
    abs_growingDensityInteriorUnitLogSlope_le_seven q (1-q) 0 0 hq.1 (sub_nonneg.mpr hq'.le) left l r₀
  have hS (s : Fin (m+1) → Fin 2) : |S s-F s|≤2*J*ε := by
    have hPair (b : Fin m) (hb : b=i ∨ b=j) (left : Bool) :
        |growingDensityPinnedRowLogScore W r branch (growingDensityPinnedTableCapacity W r x.1)
          q y (kernelPathSignEquiv (m+1) s) (growingDensityInteriorDerivativeEdge b left) b.succ.castSucc-
          f left (s b.castSucc) (s b.succ)|≤J*ε := by
      rw [probeBranch_row_off branch r q y x b left s (hOff b hb)]
      obtain ⟨hCap,hx,hy⟩ := hLocal b hb
      exact hSlope q hq ε (by unfold ε; positivity) he _ _ _ hCap hx hy _ _ _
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
    apply mul_nonneg _ (by split <;> positivity)
    exact Finset.prod_nonneg fun b _ ↦ mul_nonneg (by unfold kernelPoissonWeight; positivity)
      (kernelMultinomialWeight_nonneg _ _)
  have hWeighted : |∑ s,z s*S s|≤K*t*Z := by
    rcases hZ.eq_or_lt with hZero|hPos
    · have hZero' (s : Fin (m+1) → Fin 2) : z s=0 :=
        le_antisymm ((Finset.single_le_sum (fun j _ ↦ hz j) (Finset.mem_univ s)).trans_eq hZero.symm) (hz s)
      simp [hZero',← hZero]
    · have hMean' (b : Fin m) (hb : b=i ∨ b=j) (left : Bool) :=
        hMean q hq m branch r b (hPadding b hb).1 (hPadding b hb).2 y hy x (hTransfer b hb) hPos (f left) 7 (hB left)
      have h₁ := hMean' i (Or.inl rfl) false
      have h₂ := hMean' j (Or.inr rfl) true
      have hCancel := growingDensityFrozenInteriorUnitPerronScores_add_zero hq.1 hq'
      have hFrozen : |(∑ s,z s*F s)/Z|≤280*t := by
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
        exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by unfold t w; ring))
      have hF : |∑ s,z s*F s|≤(280*t)*Z := by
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
      have hAdd : 2*J*ε+280*t≤K*t := by
        have hpT : p≤t := Real.rpow_le_rpow_of_exponent_le hw (by norm_num)
        unfold K ε
        nlinarith only [mul_le_mul_of_nonneg_left hpT (show 0≤2*J*A by positivity)]
      calc
        _ ≤ |(∑ s,z s*S s)-(∑ s,z s*F s)|+|∑ s,z s*F s| := by
          simpa only [sub_add_cancel] using (abs_add_le ((∑ s,z s*S s)-(∑ s,z s*F s)) (∑ s,z s*F s))
        _ ≤ (2*J*ε)*Z+(280*t)*Z := add_le_add hSF hF
        _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hAdd hZ
  unfold growingDensityPinnedFixedTableScoreNumerator
  rw [← Fintype.sum_equiv (kernelPathSignEquiv (m+1)) _ _ (fun _ ↦ rfl)]
  simp_rw [probeBranchTableWeight_eq_signWeight,mul_assoc,← Finset.mul_sum]
  rw [probeBranch_mass_eq]
  change |H*(∑ s,z s*S s)|≤K*(t*(H*Z))
  rw [abs_mul,abs_of_nonneg hH]
  exact (mul_le_mul_of_nonneg_left hWeighted hH).trans_eq (by ring)

end NHBandPoisson

