module

public import NHBandPoisson.GrowingDensityPinnedBranchLogScore
public import NHBandPoisson.GrowingDensityPinnedInteriorScoreReadout
public import NHBandPoisson.GrowingDensityPinnedTransversePairMean

/-! On a near-flat table each of the two row scores is a local
conditional orientation readout. Their two frozen means cancel. -/

@[expose] public noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace NHBandPoisson

def growingDensityPinnedFixedTableScoreNumerator {n : ℕ} (W : ℕ) (r : Fin (n+1)) (b : Bool)
    (q : ℝ) (y : Fin n → ℝ) (x : KernelFullTable n) (e : Fin n) : ℝ :=
  ∑ κ : OpenPathEdgeAssignment n,
    growingDensityPinnedFixedSignTableWeight W r b κ q y x *
      growingDensityPinnedFixedSignTableScore W r b κ q y x e

theorem exists_growingDensityPinnedFixedTableScore_widthRate {Q : ℝ}
    (hQ₀ : 0≤Q) (hQ₁ : Q<1) (D C A : ℝ) (hD : 0≤D) (hC : 0≤C) (hA : 0≤A) :
    ∃ a>0, ∃ K≥0, ∀ᶠ W : ℕ in atTop,
      let k := growingDensitySignWindowPadding a W
      ∀ q∈Icc 0 Q, ∀ m : ℕ, ∀ (r : Fin (m+2)) (i j : Fin m),
      i.succ=j.castSucc →
      (∀ b : Fin m, b=i ∨ b=j → k≤b.val ∧ b.val+k<m) →
      ∀ y : Fin (m+1) → ℝ, (∀ e,|y e|≤D) → ∀ x : KernelFullTable (m+1),
      (∀ b : Fin m, b=i ∨ b=j →
        |(growingDensityPinnedTableCapacity W r x.1 b.succ.castSucc:ℝ)/(W:ℝ)-(1-q)|≤A*(W:ℝ)^(-(1:ℝ)/20) ∧
        |y b.castSucc|≤A*(W:ℝ)^(-(1:ℝ)/20) ∧ |y b.succ|≤A*(W:ℝ)^(-(1:ℝ)/20)) →
      (∀ b : Fin m, b=i ∨ b=j → ∀ u : Fin m, u.val ≤ b.val+k → b.val ≤ u.val+k → ∀ l r₀,
        |growingDensityPinnedTransverseInteriorTransfer W r q y x u l r₀-kernelReferenceTransfer q l r₀|≤
          C*(W:ℝ)^(-(1:ℝ)/20)*kernelReferenceTransfer q l r₀) →
      |growingDensityPinnedFixedTableScoreNumerator W r true q y x i.succ|≤
        K*(W:ℝ)^(-(1:ℝ)/40)*growingDensityPinnedFixedTableBranchMass W r true q y x := by
  obtain ⟨a,ha,hMean⟩ := exists_growingDensityPinnedTransversePairMean_widthRate hQ₀ hQ₁ D C hD hC
  obtain ⟨J,hJ,hSlope⟩ := exists_growingDensityInteriorUnitLogSlope_close hQ₀ hQ₁
  let δ := 1-Q
  have hδ : 0<δ := sub_pos.mpr hQ₁
  let K := 2*J*A+280
  refine ⟨a,ha,K,by unfold K; positivity,?_⟩
  have hCast : Filter.Tendsto (fun W : ℕ ↦ (W:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hSmall := ((tendsto_rpow_neg_atTop (show (0:ℝ)<1/20 by norm_num)).comp hCast).eventually_le_const
    (show 0<δ/(2*(A+1)) by positivity)
  filter_upwards [hMean,eventually_ge_atTop (1:ℕ),hSmall] with W hMean hW hSmall
  intro k q hq m r i j hij hPadding y hy x hLocal hTransfer
  let w : ℝ := W
  let p := w^(-(1:ℝ)/20)
  let t := w^(-(1:ℝ)/40)
  let ε := A*p
  let z := growingDensityPinnedTransverseSignWeight W r q y x
  let Z := ∑ s,z s
  let H := growingDensityPinnedTransverseCommonFactor W r q x
  let S (s : Fin (m+1) → Fin 2) :=
    growingDensityPinnedFixedSignTableScore W r true (kernelPathSignEquiv (m+1) s) q y x i.succ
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
        |growingDensityPinnedRowLogScore W r true (growingDensityPinnedTableCapacity W r x.1)
          q y (kernelPathSignEquiv (m+1) s) (growingDensityInteriorDerivativeEdge b left) b.succ.castSucc-
          f left (s b.castSucc) (s b.succ)|≤J*ε := by
      rw [growingDensityPinnedRowLogScore_eq_interiorUnit]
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
  obtain ⟨hL,hR,hT⟩ := growingDensityPinnedTransverseSignFactors_nonneg r q D hq.1 hq'.le hD y hy x
  have hz (s : Fin (m+1) → Fin 2) : 0≤z s := by
    unfold z growingDensityPinnedTransverseSignWeight growingDensityTransferSignWeight
    exact mul_nonneg (mul_nonneg (hL _) (Finset.prod_nonneg fun u _ ↦ hT u _ _)) (hR _)
  have hZ : 0≤Z := Finset.sum_nonneg fun s _ ↦ hz s
  have hH : 0≤H := by
    unfold H growingDensityPinnedTransverseCommonFactor growingDensityPinnedReferenceBranchFactor
      growingDensityPinnedTableReferenceWeight kernelReferenceTableProduct
    apply mul_nonneg _ (by simp; positivity)
    exact Finset.prod_nonneg fun b _ ↦ mul_nonneg (by unfold kernelPoissonWeight; positivity)
      (kernelMultinomialWeight_nonneg _ _)
  have hWeighted : |∑ s,z s*S s|≤K*t*Z := by
    rcases hZ.eq_or_lt with hZero|hPos
    · have hZero' (s : Fin (m+1) → Fin 2) : z s=0 :=
        le_antisymm ((Finset.single_le_sum (fun j _ ↦ hz j) (Finset.mem_univ s)).trans_eq hZero.symm) (hz s)
      simp [hZero',← hZero]
    · have hMean' (b : Fin m) (hb : b=i ∨ b=j) (left : Bool) :=
        hMean q hq m r b (hPadding b hb).1 (hPadding b hb).2 y hy x (hTransfer b hb) hPos (f left) 7 (hB left)
      have h₁ := hMean' i (Or.inl rfl) false
      have h₂ := hMean' j (Or.inr rfl) true
      have hCancel := growingDensityFrozenInteriorUnitPerronScores_add_zero hq.1 hq'
      have hFrozen : |(∑ s,z s*F s)/Z|≤280*t := by
        change growingDensityPerronPairExpectation q (f true)+growingDensityPerronPairExpectation q (f false)=0 at hCancel
        have hF : (∑ s,z s*F s)/Z =
            (growingDensityPinnedTransversePairMean W r q y x i (f false)-growingDensityPerronPairExpectation q (f false))+
            (growingDensityPinnedTransversePairMean W r q y x j (f true)-growingDensityPerronPairExpectation q (f true)) := by
          unfold F
          simp_rw [mul_add,Finset.sum_add_distrib,add_div]
          change growingDensityPinnedTransversePairMean W r q y x i (f false)+
            growingDensityPinnedTransversePairMean W r q y x j (f true)=_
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
  simp_rw [growingDensityPinnedTransverseTableWeight_eq_signWeight,mul_assoc,← Finset.mul_sum]
  rw [growingDensityPinnedFixedTableBranchMass_transverse_eq_signSum]
  change |H*(∑ s,z s*S s)|≤K*(t*(H*Z))
  rw [abs_mul,abs_of_nonneg hH]
  exact (mul_le_mul_of_nonneg_left hWeighted hH).trans_eq (by ring)

end NHBandPoisson
