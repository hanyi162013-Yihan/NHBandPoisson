module

public import NHBandPoisson.CrossoverRankOneMixedRadialFields
public import NHBandPoisson.CrossoverRankOneGaugedRowSupport
public import NHBandPoisson.CrossoverRankOneDefectRowProduct
public import NHBandPoisson.CrossoverBorderedDefectDeterminant

/-! The absolute determinant bound for mixed radial integrations
in Section 16. Each unresolved radial pays a fixed polynomial
factor while only the defective increments pay real-linear costs. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "I" => (J × (Fin 1 × Fin 1))
local notation "S" => (I ⊕ I)
local notation "next" => finRotate (l+1)
local notation "prev" => Equiv.symm (finRotate (l+1))

set_option maxHeartbeats 2200000 in
theorem prod_crossoverRankOneMixedDifferenceRows_le
    (D : Finset J) (w : ℕ) (a : ℂ) (q : ℝ) (b y : J→ℝ) (R : J→ℂ)
    (ha : ‖a‖≤1) {ε K : ℝ} (hε : 0≤ε) (hK : 0≤K)
    (hB : ∀ i∉D, |b i|≤ε)
    (hR : ∀ i, prev i∉D → i∉D → ‖crossoverRankOneRadialMeanField w q y i‖≤4) :
    let b₀ := crossoverCutScalarIncrements D b
    let y₀ := crossoverCutScalarIncrements D y
    let R₀ := crossoverRankOneRadialMeanField w q y₀
    (∀ i, ‖R₀ i‖≤4) →
    let A := crossoverRankOneLocalGauged b₀ y₀ R₀ a
    let M := crossoverRankOneMixedRadialField D w q y R
    let B := crossoverRankOneLocalGauged b y M a
    (∏ j∈crossoverAugmentedDefectRows 1 D, (1+K*‖crossoverMatrixRow (B-A) j‖))≤
      ((1+40*K*Real.sqrt 6)*Real.exp (2*ε))^(6*D.card)*
        Real.exp (4*(∑ i∈D,|b i|))*
        (∏ i∈crossoverRankOneRadialDefectSites D, (1+‖R i‖))^2 := by
  intro b₀ y₀ R₀ hR₀ A M B
  let F := crossoverAugmentedDefectRows 1 D
  let C := 1+40*K*Real.sqrt 6
  let r := crossoverRankOneDefectRadialWeight D R
  let d (j : S) := |b (ginibreRingAugmentedSite j)|+|b (next (ginibreRingAugmentedSite j))|
  let u (j : S) := 1+K*‖crossoverMatrixRow (B-A) j‖
  have hB₀ (i : J) : |b₀ i|≤|b i| := by
    unfold b₀ crossoverCutScalarIncrements
    split_ifs <;> simp
  have hr (i : J) : 1 ≤ r i := one_le_crossoverRankOneDefectRadialWeight D R i
  have hM (i : J) : ‖M i‖≤4*r i := by
    unfold M crossoverRankOneMixedRadialField r crossoverRankOneDefectRadialWeight
    split_ifs with hi
    · nlinarith only [norm_nonneg (R i)]
    · push Not at hi
      simpa only [mul_one] using hR i hi.1 hi.2
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have hEntryCost (j : S) : u j≤C*r (ginibreRingAugmentedSite j)*Real.exp (d j) := by
    let i := ginibreRingAugmentedSite j
    let e := Real.exp (d j)
    have he : 1 ≤ e := Real.one_le_exp (by unfold d; positivity)
    have he₀ : 0 ≤ e := zero_le_one.trans he
    have hd (i' : J) (hi' : i'=i ∨ i'=next i) : Real.exp |b i'| ≤ e := by
      apply Real.exp_le_exp.mpr
      rcases hi' with rfl|rfl
      · exact le_add_of_nonneg_right (abs_nonneg _)
      · exact le_add_of_nonneg_left (abs_nonneg _)
    have hE (v : J → ℝ) (hv : ∀ k, |v k|≤|b k|) :
        4*(2+Real.exp |v i|+Real.exp |v (next i)|)≤16*e := by
      have h₀ := (Real.exp_le_exp.mpr (hv i)).trans (hd i (Or.inl rfl))
      have h₁ := (Real.exp_le_exp.mpr (hv (next i))).trans (hd (next i) (Or.inr rfl))
      linarith only [he,h₀,h₁]
    have hBrow : ‖crossoverMatrixRow B j‖≤Real.sqrt 6*(4*r i+16*e) :=
      (norm_crossoverRankOneLocalGauged_row_le b y M a ha j).trans
        (mul_le_mul_of_nonneg_left (add_le_add (hM i) (hE b (fun _ ↦ le_rfl))) (Real.sqrt_nonneg _))
    have hArow : ‖crossoverMatrixRow A j‖≤Real.sqrt 6*(4+16*e) :=
      (norm_crossoverRankOneLocalGauged_row_le b₀ y₀ R₀ a ha j).trans
        (mul_le_mul_of_nonneg_left (add_le_add (hR₀ i) (hE b₀ hB₀)) (Real.sqrt_nonneg _))
    have hDiff : ‖crossoverMatrixRow (B-A) j‖≤Real.sqrt 6*(40*(r i*e)) := by
      rw [show crossoverMatrixRow (B-A) j =
        crossoverMatrixRow B j-crossoverMatrixRow A j from rfl]
      refine (norm_sub_le _ _).trans ((add_le_add hBrow hArow).trans ?_)
      change Real.sqrt 6*(4*r i+16*e)+Real.sqrt 6*(4+16*e) ≤ _
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      have h₀ : r i ≤ r i*e := le_mul_of_one_le_right (zero_le_one.trans (hr i)) he
      have h₁ : e ≤ r i*e := le_mul_of_one_le_left he₀ (hr i)
      linarith only [h₀,h₁,he]
    change 1+K*‖crossoverMatrixRow (B-A) j‖≤C*r i*e
    calc
      _ ≤ 1+K*(Real.sqrt 6*(40*(r i*e))) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hDiff hK) _
      _ ≤ r i*e+K*(Real.sqrt 6*(40*(r i*e))) :=
        add_le_add_left (he.trans (le_mul_of_one_le_left he₀ (hr i))) _
      _ = _ := by unfold C; ring
  change (∏ j ∈ F, u j) ≤
        (C*Real.exp (2*ε))^(6*D.card)*Real.exp (4*(∑ i ∈ D, |b i|))*
          (∏ i ∈ crossoverRankOneRadialDefectSites D, (1+‖R i‖))^2
  have hP := Finset.prod_le_prod₀ (s := F) (fun j _ ↦ by unfold u; positivity)
    (fun j _ ↦ hEntryCost j)
  simp only [Finset.prod_mul_distrib,Finset.prod_const,← Real.exp_sum] at hP
  have hExp := Real.exp_le_exp.mpr (sum_crossoverRankOneDefectRows_abs_le D b hε hB)
  change Real.exp (∑ j ∈ F, d j) ≤ _ at hExp
  rw [Real.exp_add] at hExp
  have hRank : F.card≤6*D.card := by
    simpa only [one_pow,mul_one] using card_crossoverAugmentedDefectRows_le 1 D
  refine hP.trans ?_
  calc
    _ ≤ C^F.card*(∏ i ∈ crossoverRankOneRadialDefectSites D, (1+‖R i‖))^2*
        (Real.exp (2*ε*(F.card:ℝ))*Real.exp (4*(∑ i ∈ D, |b i|))) := by
      have hRprod := prod_crossoverRankOneDefectRows_radialWeight_le D R
      gcongr
    _ = (C*Real.exp (2*ε))^F.card*Real.exp (4*(∑ i ∈ D, |b i|))*
        (∏ i ∈ crossoverRankOneRadialDefectSites D, (1+‖R i‖))^2 := by
      rw [mul_pow,← Real.exp_nat_mul,
        show (F.card:ℝ)*(2*ε)=2*ε*(F.card:ℝ) by ring]
      ring
    _ ≤ _ := by
      have hBase : 1≤C*Real.exp (2*ε) :=
        (Real.one_le_exp (by positivity : 0≤2*ε)).trans
          (le_mul_of_one_le_left (Real.exp_nonneg _) hC)
      gcongr

set_option maxHeartbeats 2200000 in
theorem norm_det_crossoverRankOneMixedBorder_ratio_le_at_energy
    (D : Finset J) (w : ℕ) (a : ℂ) (q : ℝ) (b y : J → ℝ) (R : J → ℂ)
    (P : Matrix S (Fin 2) ℂ) (Q : Matrix (Fin 2) S ℂ)
    (hP : Pᴴ*P=1) (hQ : Q*Qᴴ=1) (ha : ‖a‖≤1)
    {ε K : ℝ} (hε : 0≤ε) (hK : 0≤K) (hB : ∀ i ∉ D, |b i|≤ε)
    (hR : ∀ i, prev i ∉ D → i ∉ D → ‖crossoverRankOneRadialMeanField w q y i‖≤4) :
    let b₀ := crossoverCutScalarIncrements D b
    let y₀ := crossoverCutScalarIncrements D y
    let R₀ := crossoverRankOneRadialMeanField w q y₀
    let A := crossoverRankOneLocalGauged b₀ y₀ R₀ a
    (∀ i, ‖R₀ i‖≤4) → IsUnit A.det → ‖A⁻¹‖≤K →
    let M := crossoverRankOneMixedRadialField D w q y R
    ‖(crossoverRankOneLocalBorder b y M a P Q).det / A.det‖ ≤
      K^2*Real.exp 1*((1+40*K*Real.sqrt 6)*Real.exp (2*ε))^(6*D.card)*
        Real.exp (4*(∑ i ∈ D, |b i|))*
        (∏ i ∈ crossoverRankOneRadialDefectSites D, (1+‖R i‖))^2 := by
  intro b₀ y₀ R₀ A hR₀ hA hInv M
  let B := crossoverRankOneLocalGauged b y M a
  let F := crossoverAugmentedDefectRows 1 D
  let C := 1+40*K*Real.sqrt 6
  let u (j : S) := 1+K*‖crossoverMatrixRow (B-A) j‖
  have hRows (i : S) (hi : i ∉ F) (j : S) : B i j=A i j :=
    crossoverRankOneMixedRadial_rows_eq_of_notMem_at_energy D w a q b y R i hi j
  have hBorder := norm_det_crossoverBorderedDefect_ratio_isometries_le A B P Q
    hA F hRows hK hInv hP hQ
  simp only [Fintype.card_fin,Nat.cast_ofNat,show (2:ℝ)/2=1 by norm_num] at hBorder
  have hProduct := prod_crossoverRankOneMixedDifferenceRows_le D w a q b y R ha hε hK hB hR hR₀
  refine hBorder.trans ?_
  change K^2*Real.exp 1*(∏ j ∈ F, u j) ≤ _
  refine (mul_le_mul_of_nonneg_left hProduct (by positivity)).trans_eq ?_
  ring

theorem norm_det_crossoverRankOneMixedBorder_ratio_le
    (D : Finset J) (w : ℕ) (a : ℂ) (b y : J → ℝ) (R : J → ℂ)
    (P : Matrix S (Fin 2) ℂ) (Q : Matrix (Fin 2) S ℂ)
    (hP : Pᴴ*P=1) (hQ : Q*Qᴴ=1) (ha : ‖a‖≤1)
    {ε K : ℝ} (hε : 0≤ε) (hK : 0≤K) (hB : ∀ i ∉ D, |b i|≤ε)
    (hR : ∀ i, prev i ∉ D → i ∉ D → ‖crossoverRankOneRadialMeanField w (‖a‖^2) y i‖≤4) :
    let q := ‖a‖^2
    let b₀ := crossoverCutScalarIncrements D b
    let y₀ := crossoverCutScalarIncrements D y
    let R₀ := crossoverRankOneRadialMeanField w q y₀
    let A := crossoverRankOneLocalGauged b₀ y₀ R₀ a
    (∀ i, ‖R₀ i‖≤4) → IsUnit A.det → ‖A⁻¹‖≤K →
    let M := crossoverRankOneMixedRadialField D w q y R
    ‖(crossoverRankOneLocalBorder b y M a P Q).det / A.det‖ ≤
      K^2*Real.exp 1*((1+40*K*Real.sqrt 6)*Real.exp (2*ε))^(6*D.card)*
        Real.exp (4*(∑ i ∈ D, |b i|))*
        (∏ i ∈ crossoverRankOneRadialDefectSites D, (1+‖R i‖))^2 :=
  norm_det_crossoverRankOneMixedBorder_ratio_le_at_energy D w a (‖a‖^2) b y R P Q
    hP hQ ha hε hK hB hR

theorem exists_crossoverRankOneTwoEnergyDefectBorder_abs_le {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ ε d C K₀ ρ : ℝ, 0<ε ∧ 0<d ∧ 0<C ∧ 0<K₀ ∧ 0<ρ ∧ ρ<1 ∧ ∃ W₀ : ℕ,
      ∀ w≥W₀, ∀ l : ℕ, 3≤l+1 → ∀ a z : ℂ, δ≤1-‖a‖^2 → δ≤1-‖z‖^2 →
      |‖z‖^2-‖a‖^2|≤d →
      ∀ (b y : Fin (l+1) → ℝ) (D : Finset (Fin (l+1))) (R : Fin (l+1) → ℂ),
      (∑ i, b i)=0 → (∀ i ∉ D, |b i|≤ε ∧ |y i|≤ε) →
      let I₀ := Fin (l+1) × (Fin 1 × Fin 1)
      ∀ (P : Matrix (I₀ ⊕ I₀) (Fin 2) ℂ) (Q : Matrix (Fin 2) (I₀ ⊕ I₀) ℂ),
      Pᴴ*P=1 → Q*Qᴴ=1 →
      let b₀ := crossoverCutScalarIncrements D b
      let y₀ := crossoverCutScalarIncrements D y
      let M := crossoverRankOneMixedRadialField D w (‖z‖^2) y R
      ‖(crossoverRankOneLocalBorder b y M a P Q).det‖ ≤
        C*K₀^D.card*‖(ginibreRingGaugedAugmentedFlat l 1 a).det‖*
          Real.exp (C*((∑ i ∈ D, |b i|)+(∑ i, (b₀ i)^2)+(∑ i, (y₀ i)^2)+
            ((l+1:ℕ):ℝ)*(|‖z‖^2-‖a‖^2|+ρ^(w+1))))*
          (∏ i ∈ crossoverRankOneRadialDefectSites D, (1+‖R i‖))^2 := by
  obtain ⟨ε,d,C,K,ρ,hε,hd,hC,hK,hρ,hρ₁,W₀,H⟩ :=
    exists_crossoverRankOneTwoEnergyDefectRadialComparison hδ hδ₁
  let C₀ := 1+C+4+K^2*Real.exp 1
  let K₀ := ((1+40*K*Real.sqrt 6)*Real.exp (2*ε))^6
  have hC₀ : 0 < C₀ := by unfold C₀; positivity
  have hK₀ : 0 < K₀ := by unfold K₀; positivity
  refine ⟨ε,d,C₀,K₀,ρ,hε,hd,hC₀,hK₀,hρ,hρ₁,W₀,?_⟩
  intro w hw l hl a z ha hz hGap b y D R hSum hGood I₀ P Q hP hQ b₀ y₀ M
  let R₀ := crossoverRankOneRadialMeanField w (‖z‖^2) y₀
  let A := crossoverRankOneLocalGauged b₀ y₀ R₀ a
  let V := ∑ i ∈ D, |b i|
  let Z := V+(∑ i, (b₀ i)^2)+(∑ i, (y₀ i)^2)+((l+1:ℕ):ℝ)*(|‖z‖^2-‖a‖^2|+ρ^(w+1))
  let G := (∏ i ∈ crossoverRankOneRadialDefectSites D, (1+‖R i‖))^2
  let F := ‖(ginibreRingGaugedAugmentedFlat l 1 a).det‖
  have ha₁ : ‖a‖≤1 := by nlinarith only [norm_nonneg a,ha,hδ,sq_nonneg (‖a‖-1)]
  obtain ⟨hR₀,hR,hA,hInv,hDet⟩ := H w hw l hl a z ha hz hGap b y D hSum hGood
  have hA₀ : 0<‖A.det‖ := norm_pos_iff.mpr hA.ne_zero
  have hRatio : ‖(crossoverRankOneLocalBorder b y M a P Q).det‖/‖A.det‖ ≤
      K^2*Real.exp 1*K₀^D.card*Real.exp (4*V)*G := by
    rw [← norm_div]
    have h := norm_det_crossoverRankOneMixedBorder_ratio_le_at_energy D w a (‖z‖^2) b y R P Q hP hQ ha₁
      hε.le hK.le (fun i hi ↦ (hGood i hi).1) hR hR₀ hA hInv
    simpa only [K₀,pow_mul,V,G] using h
  have hExp : Real.exp (4*V)*Real.exp (C*Z) ≤ Real.exp (C₀*Z) := by
    have hV : V≤Z := by
      unfold Z
      have hb : 0≤∑ i, (b₀ i)^2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hy : 0≤∑ i, (y₀ i)^2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have ht : 0≤((l+1:ℕ):ℝ)*(|‖z‖^2-‖a‖^2|+ρ^(w+1)) := by positivity
      linarith only [hb,hy,ht]
    have hZ : 0≤Z := (Finset.sum_nonneg (s := D) (fun i _ ↦ abs_nonneg (b i))).trans hV
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ (C+4)*Z := by linarith only [mul_le_mul_of_nonneg_left hV (by norm_num : (0:ℝ)≤4)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        unfold C₀
        linarith only [mul_nonneg (sq_nonneg K) (Real.exp_nonneg 1)]) hZ
  have hDG : ‖A.det‖≤F*Real.exp (C*Z) := hDet
  have hF : 0≤F := norm_nonneg _
  have hG : 0≤G := sq_nonneg _
  refine ((div_le_iff₀ hA₀).mp hRatio).trans ?_
  calc
    _ ≤ K^2*Real.exp 1*K₀^D.card*Real.exp (4*V)*G*(F*Real.exp (C*Z)) :=
      mul_le_mul_of_nonneg_left hDG (by positivity)
    _ = (K^2*Real.exp 1)*K₀^D.card*F*(Real.exp (4*V)*Real.exp (C*Z))*G := by ring
    _ ≤ _ := by
      change _ ≤ C₀*K₀^D.card*F*Real.exp (C₀*Z)*G
      have hC' : K^2*Real.exp 1≤C₀ := le_add_of_nonneg_left (by positivity)
      gcongr

theorem exists_crossoverRankOneMixedBorder_abs_le {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ ε C K₀ ρ : ℝ, 0<ε ∧ 0<C ∧ 0<K₀ ∧ 0<ρ ∧ ρ<1 ∧ ∃ W₀ : ℕ,
      ∀ w≥W₀, ∀ l : ℕ, 3≤l+1 → ∀ a : ℂ, δ≤1-‖a‖^2 →
      ∀ (b y : Fin (l+1) → ℝ) (D : Finset (Fin (l+1))) (R : Fin (l+1) → ℂ),
      (∑ i, b i)=0 → (∀ i ∉ D, |b i|≤ε ∧ |y i|≤ε) →
      let I₀ := Fin (l+1) × (Fin 1 × Fin 1)
      ∀ (P : Matrix (I₀ ⊕ I₀) (Fin 2) ℂ) (Q : Matrix (Fin 2) (I₀ ⊕ I₀) ℂ),
      Pᴴ*P=1 → Q*Qᴴ=1 →
      let b₀ := crossoverCutScalarIncrements D b
      let y₀ := crossoverCutScalarIncrements D y
      let M := crossoverRankOneMixedRadialField D w (‖a‖^2) y R
      ‖(crossoverRankOneLocalBorder b y M a P Q).det‖ ≤
        C*K₀^D.card*‖(ginibreRingGaugedAugmentedFlat l 1 a).det‖*
          Real.exp (C*((∑ i ∈ D, |b i|)+(∑ i, (b₀ i)^2)+(∑ i, (y₀ i)^2)+
            ((l+1:ℕ):ℝ)*ρ^(w+1)))*
          (∏ i ∈ crossoverRankOneRadialDefectSites D, (1+‖R i‖))^2 := by
  obtain ⟨ε,d,C,K₀,ρ,hε,hd,hC,hK₀,hρ,hρ',N,H⟩ :=
    exists_crossoverRankOneTwoEnergyDefectBorder_abs_le hδ hδ₁
  refine ⟨ε,C,K₀,ρ,hε,hC,hK₀,hρ,hρ',N,?_⟩
  intro w hw l hl a ha b y D R hb hGood
  have hGap : |‖a‖^2-‖a‖^2|≤d := by simpa only [sub_self,abs_zero] using hd.le
  simpa only [sub_self,abs_zero,zero_add] using
    H w hw l hl a a ha ha hGap b y D R hb hGood

end NHBandPoisson
