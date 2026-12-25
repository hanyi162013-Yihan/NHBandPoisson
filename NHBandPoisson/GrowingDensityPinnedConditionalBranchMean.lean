module

public import NHBandPoisson.GrowingDensityPinnedTransverseSignLaw
public import NHBandPoisson.GrowingDensityPinnedRootBranchRatio
public import NHBandPoisson.GrowingDensityFiniteSignWindowPerron

/-! A pointwise root-factor approximation and a conditional orientation
mean estimate give the branch-mass comparison on an individual table. -/

@[expose] public noncomputable section

open Set
open scoped BigOperators

namespace NHBandPoisson

theorem abs_growingDensityFrozenPinDistinguishedRatio_le {Q q : ℝ} (hQ : Q<1)
    (hq : q∈Icc 0 Q) (i j : Fin 2) :
    |growingDensityFrozenPinDistinguishedRatio q i j|≤(1-Q)⁻¹ := by
  let k := growingDensityFrozenPinReceivedEdges i j
  let d := 1-(k:ℝ)/3
  let a := 1-q
  let u := growingDensityFrozenPinTransverseWeight q k
  have hk : k≤2 := by unfold k growingDensityFrozenPinReceivedEdges; split_ifs <;> omega
  have hK : (k:ℝ)≤2 := by exact_mod_cast hk
  have hd : 0<d := by unfold d; linarith
  have ha : 0<a := sub_pos.mpr (hq.2.trans_lt hQ)
  have hu : d≤u := by
    unfold u growingDensityFrozenPinTransverseWeight
    exact le_add_of_nonneg_right (by positivity [div_nonneg hq.1 ha.le])
  have hu₀ : 0<u := hd.trans_le hu
  change |d/(a*u)|≤(1-Q)⁻¹
  rw [abs_of_nonneg (div_nonneg hd.le (mul_nonneg ha.le hu₀.le)),
    show d/(a*u)=(d/u)/a by rw [div_div,mul_comm a u]]
  calc
    _ ≤ 1/a := div_le_div_of_nonneg_right ((div_le_one hu₀).mpr hu) ha.le
    _ = a⁻¹ := one_div _
    _ ≤ _ := inv_anti₀ (sub_pos.mpr hQ) (by unfold a; linarith [hq.2])

theorem growingDensityPerronPairExpectation_frozenRootRatio {q : ℝ} (hq : 0≤q) (hq' : q<1) :
    growingDensityPerronPairExpectation q (growingDensityFrozenPinDistinguishedRatio q) =
      1+growingDensityFrozenPinRatioLimit q := by
  have h := growingDensityFrozenPinRatioLimit_eq_pair_expectation hq hq'
  change growingDensityFrozenPinRatioLimit q =
    growingDensityPerronPairExpectation q (growingDensityFrozenPinDistinguishedRatio q)-1 at h
  linarith only [h]

private theorem abs_growingDensity_conditionalMean_sub_mul_le {ι : Type*} [Fintype ι]
    (w f g : ι → ℝ) (c ε η : ℝ) (hw : ∀ i,0≤w i)
    (hClose : ∀ i,|f i-g i|≤ε)
    (hMean : (0<∑ i,w i) → |(∑ i,w i*g i)/(∑ i,w i)-c|≤η) :
    |(∑ i,w i*f i)-c*(∑ i,w i)|≤(ε+η)*(∑ i,w i) := by
  let Z := ∑ i,w i
  let F := ∑ i,w i*f i
  let G := ∑ i,w i*g i
  have hZ : 0≤Z := Finset.sum_nonneg fun i _ ↦ hw i
  have hDiff : |F-G|≤ε*Z := by
    unfold F G Z
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_sub,abs_mul,abs_of_nonneg (hw i),mul_comm ε]
    exact mul_le_mul_of_nonneg_left (hClose i) (hw i)
  have hCentered : |G-c*Z|≤η*Z := by
    rcases hZ.eq_or_lt with hZ₀|hZpos
    · have hW (i : ι) : w i=0 := by
        have h := Finset.single_le_sum (fun j _ ↦ hw j) (Finset.mem_univ i)
        exact le_antisymm (h.trans_eq hZ₀.symm) (hw i)
      simp [G,hW,← hZ₀]
    · rw [show G-c*Z=(G/Z-c)*Z by rw [sub_mul,div_mul_cancel₀ _ hZpos.ne'],
        abs_mul,abs_of_pos hZpos]
      exact mul_le_mul_of_nonneg_right (hMean hZpos) hZ
  change |F-c*Z|≤(ε+η)*Z
  rw [show F-c*Z=(F-G)+(G-c*Z) by ring,add_mul]
  exact (abs_add_le _ _).trans (add_le_add hDiff hCentered)

theorem abs_growingDensityPinnedFixedTableBranchMass_sub_le_of_signMeans
    {W m : ℕ} (hW : 2≤W) (r : Fin (m+2)) (q δ D : ℝ) (hq : 0≤q)
    (hδ : 0<δ) (hq' : q≤1-δ) (hδW : 12≤δ*(W:ℝ)) (hD : 0≤D)
    (y : Fin (m+1) → ℝ) (hy : ∀ e,|y e|≤D) (x : KernelFullTable (m+1))
    (hx : x∈growingDensityPinnedFeasibleTables W r)
    (hA : 0<growingDensityPinnedTableCapacity W r x.1 r)
    (g : (Fin (m+1) → Fin 2) → ℝ) (c ε η : ℝ)
    (hClose : ∀ s, |growingDensityPinnedFixedSignBranchRatio W r (kernelPathSignEquiv (m+1) s) q y x-g s|≤ε)
    (hMean : let w := growingDensityPinnedTransverseSignWeight W r q y x
      (0<∑ s,w s) → |(∑ s,w s*g s)/(∑ s,w s)-c|≤η) :
    |growingDensityPinnedFixedTableBranchMass W r false q y x -
      c*growingDensityPinnedFixedTableBranchMass W r true q y x|≤
        (ε+η)*growingDensityPinnedFixedTableBranchMass W r true q y x := by
  let H := growingDensityPinnedTransverseCommonFactor W r q x
  let w := growingDensityPinnedTransverseSignWeight W r q y x
  let f (s : Fin (m+1) → Fin 2) :=
    growingDensityPinnedFixedSignBranchRatio W r (kernelPathSignEquiv (m+1) s) q y x
  have hH : 0≤H := by
    unfold H growingDensityPinnedTransverseCommonFactor growingDensityPinnedReferenceBranchFactor
      growingDensityPinnedTableReferenceWeight kernelReferenceTableProduct
    apply mul_nonneg _ (by simp; positivity)
    exact Finset.prod_nonneg fun i _ ↦ mul_nonneg (by unfold kernelPoissonWeight; positivity)
      (kernelMultinomialWeight_nonneg _ _)
  have hDmass := growingDensityPinnedFixedTableBranchMass_distinguished_eq_signSum hW r q hq
    (by linarith) D hD y hy x hA
  have hTmass := growingDensityPinnedFixedTableBranchMass_transverse_eq_signSum W r q y x
  rw [hDmass,hTmass]
  change |H*(∑ s,w s*f s)-c*(H*∑ s,w s)|≤(ε+η)*(H*∑ s,w s)
  rcases hH.eq_or_lt with h₀|hHpos
  · simp [← h₀]
  · have hw (s : Fin (m+1) → Fin 2) : 0≤w s := by
      let κ := kernelPathSignEquiv (m+1) s
      let Z := growingDensityPinnedFixedSignTableNormalizer W r true κ q y
      have hZ : 0<Z := (by unfold growingDensityPinnedFixedSignNormalizerLower; positivity :
        0<growingDensityPinnedFixedSignNormalizerLower W (m+1) δ D).trans_le
          (growingDensityPinnedFixedSignTableNormalizer_lower hW r true κ q δ D hq hδ hq' hδW hD y hy)
      have hp := (growingDensityPinnedFixedSignTableProbability_bounds hW r true κ q δ D hq hδ hq'
        hδW hD y hy x hx).1
      have hProd : 0≤H*w s := by
        have hh := growingDensityPinnedTransverseTableWeight_eq_signWeight W r q y x s
        change 0≤growingDensityPinnedFixedSignTableWeight W r true κ q y x/Z at hp
        rw [hh] at hp
        simpa only [zero_mul] using (le_div_iff₀ hZ).mp hp
      exact (mul_le_mul_iff_right₀ hHpos).mp (by simpa [mul_comm H] using hProd)
    have h := abs_growingDensity_conditionalMean_sub_mul_le w f g c ε η hw hClose hMean
    rw [show H*(∑ s,w s*f s)-c*(H*∑ s,w s)=H*((∑ s,w s*f s)-c*(∑ s,w s)) by ring,
      abs_mul,abs_of_pos hHpos]
    exact (mul_le_mul_of_nonneg_left h hHpos.le).trans_eq (by ring)

end NHBandPoisson
