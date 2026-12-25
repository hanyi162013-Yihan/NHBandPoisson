module

public import NHBandPoisson.CrossoverRankOneCutDeterminant
public import NHBandPoisson.CrossoverRankOneMixedRadials
public import NHBandPoisson.CrossoverRankOneMixedRadialComparison

/-! The comparison determinant uses the regular radial means of
the cut angles. At every row outside the defect neighborhood, its
entries agree with the actual mixed-radial operator. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped BigOperators Matrix.Norms.L2Operator Topology

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix (Fin 1) (Fin 1) ℂ
local notation "I" => (J × (Fin 1 × Fin 1))
local notation "next" => finRotate (l+1)
local notation "prev" => Equiv.symm (finRotate (l+1))

def crossoverCutScalarIncrements (D : Finset J) (x : J → ℝ) (i : J) : ℝ :=
  if i ∈ D then 0 else x i

def crossoverRankOneRadialMeanField (n : ℕ) (q : ℝ) (y : J → ℝ) (i : J) : ℂ :=
  let W := (n+1:ℝ)
  let T := crossoverRankOneAngularFactor (y (prev i)) (y i)
  crossoverRankOneRadialMoment n 1 W (q:ℂ) T / crossoverRankOneRadialMoment n 0 W (q:ℂ) T

def crossoverRankOneMixedRadialField (D : Finset J) (n : ℕ) (q : ℝ)
    (y : J → ℝ) (R : J → ℂ) (i : J) : ℂ :=
  if prev i ∈ D ∨ i ∈ D then R i else crossoverRankOneRadialMeanField n q y i

theorem crossoverRankOneMixedRadial_rows_eq_of_notMem_at_energy (D : Finset J) (w : ℕ)
    (a : ℂ) (q : ℝ) (b y : J → ℝ) (R : J → ℂ) (i : I ⊕ I)
    (hi : i ∉ crossoverAugmentedDefectRows 1 D) :
    let b₀ := crossoverCutScalarIncrements D b
    let y₀ := crossoverCutScalarIncrements D y
    let R₀ := crossoverRankOneRadialMeanField w q y₀
    ∀ j, crossoverRankOneLocalGauged b y (crossoverRankOneMixedRadialField D w q y R) a i j =
      crossoverRankOneLocalGauged b₀ y₀ R₀ a i j := by
  intro b₀ y₀ R₀
  let k := ginibreRingAugmentedSite i
  have hGood : prev k ∉ D ∧ k ∉ D ∧ next k ∉ D := by
    simpa [crossoverAugmentedDefectRows,k] using hi
  obtain ⟨hp,hk,hn⟩ := hGood
  have hb₀ : b₀ k=b k := by simp [b₀,crossoverCutScalarIncrements,hk]
  have hbP : b₀ (prev k)=b (prev k) := by simp only [b₀,crossoverCutScalarIncrements,hp,ite_false]
  have hbN : b₀ (next k)=b (next k) := by simp only [b₀,crossoverCutScalarIncrements,hn,ite_false]
  have hy₀ : y₀ k=y k := by simp [y₀,crossoverCutScalarIncrements,hk]
  have hyP : y₀ (prev k)=y (prev k) := by simp only [y₀,crossoverCutScalarIncrements,hp,ite_false]
  have hR : R₀ k=crossoverRankOneMixedRadialField D w q y R k := by
    simp only [R₀,crossoverRankOneMixedRadialField,hp,hk,or_self,ite_false,
      crossoverRankOneRadialMeanField,hyP,hy₀]
  unfold crossoverRankOneLocalGauged
  apply crossoverLocalGaugedAugmented_row_eq_of_local
  · change crossoverRankOneScalarMatrix (Real.exp (-b (prev k)/2):ℂ) =
      crossoverRankOneScalarMatrix (Real.exp (-b₀ (prev k)/2):ℂ)
    rw [hbP]
  · change crossoverRankOneScalarMatrix (Real.exp (b k/2):ℂ) =
      crossoverRankOneScalarMatrix (Real.exp (b₀ k/2):ℂ)
    rw [hb₀]
  · change crossoverRankOneScalarMatrix (Real.exp (-b (prev (next k))/2):ℂ) =
      crossoverRankOneScalarMatrix (Real.exp (-b₀ (prev (next k))/2):ℂ)
    rw [Equiv.symm_apply_apply,hb₀]
  · change crossoverRankOneScalarMatrix (Real.exp (b (next k)/2):ℂ) =
      crossoverRankOneScalarMatrix (Real.exp (b₀ (next k)/2):ℂ)
    rw [hbN]
  · exact congrArg crossoverRankOneScalarMatrix hR.symm
  · change crossoverRankOneScalarMatrix (Complex.exp (-Complex.I*(y k:ℂ))) =
      crossoverRankOneScalarMatrix (Complex.exp (-Complex.I*(y₀ k:ℂ)))
    rw [hy₀]

theorem crossoverRankOneMixedRadial_rows_eq_of_notMem (D : Finset J) (w : ℕ)
    (a : ℂ) (b y : J → ℝ) (R : J → ℂ) (i : I ⊕ I)
    (hi : i ∉ crossoverAugmentedDefectRows 1 D) :
    let q := ‖a‖^2
    let b₀ := crossoverCutScalarIncrements D b
    let y₀ := crossoverCutScalarIncrements D y
    let R₀ := crossoverRankOneRadialMeanField w q y₀
    ∀ j, crossoverRankOneLocalGauged b y (crossoverRankOneMixedRadialField D w q y R) a i j =
      crossoverRankOneLocalGauged b₀ y₀ R₀ a i j :=
  crossoverRankOneMixedRadial_rows_eq_of_notMem_at_energy D w a (‖a‖^2) b y R i hi

theorem exists_crossoverRankOneTwoEnergyDefectRadialComparison {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ ε d C K ρ : ℝ, 0 < ε ∧ 0 < d ∧ 0 < C ∧ 0 < K ∧ 0 < ρ ∧ ρ < 1 ∧ ∃ W₀ : ℕ,
      ∀ w ≥ W₀, ∀ l : ℕ, 3 ≤ l+1 → ∀ a z : ℂ, δ ≤ 1-‖a‖^2 → δ ≤ 1-‖z‖^2 →
      |‖z‖^2-‖a‖^2|≤d →
      ∀ (b y : Fin (l+1) → ℝ) (D : Finset (Fin (l+1))),
      (∑ i, b i)=0 → (∀ i ∉ D, |b i|≤ε ∧ |y i|≤ε) →
      let b₀ := crossoverCutScalarIncrements D b
      let y₀ := crossoverCutScalarIncrements D y
      let R₀ := crossoverRankOneRadialMeanField w (‖z‖^2) y₀
      let A := crossoverRankOneLocalGauged b₀ y₀ R₀ a
      (∀ i, ‖R₀ i‖≤4) ∧
      (∀ i : Fin (l+1), (finRotate (l+1)).symm i ∉ D → i ∉ D →
        ‖crossoverRankOneRadialMeanField w (‖z‖^2) y i‖≤4) ∧
      IsUnit A.det ∧ ‖A⁻¹‖≤K ∧ ‖A.det‖≤‖(ginibreRingGaugedAugmentedFlat l 1 a).det‖*
        Real.exp (C*((∑ i ∈ D, |b i|)+(∑ i, (b₀ i)^2)+(∑ i, (y₀ i)^2)+((l+1:ℕ):ℝ)*(|‖z‖^2-‖a‖^2|+ρ^(w+1)))) := by
  obtain ⟨ε,C,K,hε,hC,hK,H⟩ := exists_crossoverRankOneCutDeterminant_bounds hδ
  obtain ⟨η,ρ,C₀,hη,hρ,hρ₁,hC₀,W₀,HR⟩ := exists_crossoverRankOneRadialMoments_regular
    (sub_nonneg.mpr hδ₁) (sub_lt_self _ hδ : 1-δ < 1)
  let e := min ε (min η 1/2)
  have hDecay : Tendsto (fun w : ℕ ↦ (2:ℝ)*ρ^(w+1)) atTop (𝓝 0) := by
    simpa only [pow_succ,mul_assoc,mul_zero,zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ₁).mul_const ρ).const_mul 2
  let d := ε/4
  obtain ⟨W₁,hW₁⟩ := eventually_atTop.1 (hDecay.eventually_le_const (half_pos hε))
  have heη : 0 < min η 1 := lt_min hη zero_lt_one
  refine ⟨e,d,2*C,K,ρ,lt_min hε (half_pos heη),by unfold d; positivity,
    by positivity,hK,hρ,hρ₁,max W₀ W₁,?_⟩
  intro w hw l hl a z ha hz hGap b y D hSum hGood b₀ y₀ R₀ A
  have hCut (i : Fin (l+1)) : |b₀ i| ≤ e ∧ |y₀ i| ≤ e := by
    by_cases hi : i ∈ D
    · have he : 0 ≤ e := le_min hε.le (by positivity)
      simp [b₀,y₀,crossoverCutScalarIncrements,hi,he]
    · simpa [b₀,y₀,crossoverCutScalarIncrements,hi] using hGood i hi
  let t := 2*(|‖z‖^2-‖a‖^2|+ρ^(w+1))
  have hT (i : Fin (l+1)) : |y₀ ((finRotate (l+1)).symm i)|+|y₀ i| ≤ min η 1 := by
    have he : e ≤ min η 1/2 := min_le_right _ _
    linarith only [(hCut ((finRotate (l+1)).symm i)).2,(hCut i).2,he]
  have hq : ‖z‖^2 ≤ 1-δ := by linarith only [hz]
  have hq₁ : ‖z‖^2 ≤ 1 := hq.trans (sub_le_self _ hδ.le)
  have hNorm (v : Fin (l+1) → ℝ) (i : Fin (l+1))
      (hi : |v ((finRotate (l+1)).symm i)|+|v i| ≤ min η 1) :
      ‖crossoverRankOneRadialMeanField w (‖z‖^2) v i‖≤4 := by
    let T := crossoverRankOneAngularFactor (v ((finRotate (l+1)).symm i)) (v i)
    let q := ‖z‖^2
    let F := crossoverRankOneRadialMeanField w q v i
    have hE : ‖F-(1-(q:ℂ)/T)‖≤2 := by
      refine (HR w ((le_max_left _ _).trans hw) (sq_nonneg ‖z‖) hq
        (hi.trans (min_le_left _ _))).2.2.trans ?_
      exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ hρ.le hρ₁.le)
    have hS : ‖(1-(q:ℂ)/T)-(1-(q:ℂ))‖≤1 :=
      (norm_crossoverScalarRadial_sub_flat_le (sq_nonneg ‖z‖) hq₁
        (hi.trans (min_le_right _ _))).trans (hi.trans (min_le_right _ _))
    have hB : ‖1-(q:ℂ)‖≤1 := by
      rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hq₁)]
      exact sub_le_self _ (sq_nonneg _)
    change ‖F‖ ≤ _
    rw [show F=(F-(1-(q:ℂ)/T))+(((1-(q:ℂ)/T)-(1-(q:ℂ)))+(1-(q:ℂ))) by abel]
    exact (norm_add_le _ _).trans ((add_le_add hE
      ((norm_add_le _ _).trans (add_le_add hS hB))).trans_eq (by norm_num))
  have hR (i : Fin (l+1)) : ‖R₀ i-(1-(‖a‖^2:ℝ)/crossoverRankOneAngularFactor
      (y₀ ((finRotate (l+1)).symm i)) (y₀ i))‖ ≤ t := by
    let A₀ := crossoverRankOneRegularMean a y₀
    let Z₀ := crossoverRankOneRegularMean z y₀
    have hA₀ : A₀ i=1-(‖a‖^2:ℝ)/crossoverRankOneAngularFactor
        (y₀ ((finRotate (l+1)).symm i)) (y₀ i) := by
      unfold A₀ crossoverRankOneRegularMean
      rw [Complex.normSq_eq_norm_sq]
    rw [← hA₀]
    have hOne : ‖R₀ i-Z₀ i‖≤2*ρ^(w+1) := by
      simpa only [R₀,Z₀,crossoverRankOneRegularMean,crossoverRankOneRadialMeanField,
        Complex.normSq_eq_norm_sq] using
        (HR w ((le_max_left _ _).trans hw) (sq_nonneg ‖z‖) hq
          ((hT i).trans (min_le_left _ _))).2.2
    have hSmall : e≤1/2 := (min_le_right _ _).trans
      (div_le_div_of_nonneg_right (min_le_right η 1) (by norm_num))
    have hTwo := norm_crossoverRankOneRegularMean_sub_test_le a z y₀
      (fun j ↦ (hCut j).2.trans hSmall) i
    calc
      _ = ‖(R₀ i-Z₀ i)+(Z₀ i-A₀ i)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := (add_le_add hOne hTwo).trans_eq (by unfold t; ring)
  have ht : t≤ε := by
    have hTail := hW₁ w ((le_max_right _ _).trans hw)
    unfold d at hGap
    unfold t
    linarith only [hTail,hGap]
  obtain ⟨hA,hInv,hDet⟩ := H l hl a ha b₀ y₀ R₀ t (by positivity) ht
    (fun i ↦ ⟨(hCut i).1.trans (min_le_left _ _),(hCut i).2.trans (min_le_left _ _)⟩) hR
  have hSum₀ : |∑ i, b₀ i| ≤ ∑ i ∈ D, |b i| := by
    let S := (Finset.univ : Finset (Fin (l+1))) \ D
    have hSumS : (∑ i, b₀ i) = ∑ i ∈ S, b i := by
      have hSub : (∑ i ∈ S, b₀ i) = ∑ i, b₀ i :=
        Finset.sum_subset (Finset.subset_univ S) (fun i _ hi ↦ by
        have hiD : i ∈ D := by simpa [S] using hi
        simp only [b₀,crossoverCutScalarIncrements,hiD,ite_true])
      exact hSub.symm.trans (Finset.sum_congr rfl fun i hi ↦ by
        simp only [b₀,crossoverCutScalarIncrements,(Finset.mem_sdiff.mp hi).2,ite_false])
    have hSplit : (∑ i, b₀ i) + ∑ i ∈ D, b i = 0 := by
      rw [hSumS]
      exact (Finset.sum_sdiff (Finset.subset_univ D)).trans hSum
    rw [show (∑ i, b₀ i) = -(∑ i ∈ D, b i) by linarith only [hSplit],abs_neg]
    exact Finset.abs_sum_le_sum_abs _ _
  refine ⟨fun i ↦ hNorm y₀ i (hT i),?_,hA,hInv,hDet.trans ?_⟩
  · intro i hip hi
    apply hNorm y i
    have he : e ≤ min η 1/2 := min_le_right _ _
    linarith only [(hGood ((finRotate (l+1)).symm i) hip).2,(hGood i hi).2,he]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  unfold t
  calc
    _ ≤ C*(2*((∑ i ∈ D, |b i|)+(∑ i, (b₀ i)^2)+(∑ i, (y₀ i)^2)+((l+1:ℕ):ℝ)*(|‖z‖^2-‖a‖^2|+ρ^(w+1)))) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      linarith only [hSum₀,Finset.sum_nonneg (s := D) (fun i _ ↦ abs_nonneg (b i)),
        Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (l+1)))) (fun i _ ↦ sq_nonneg (b₀ i)),
        Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (l+1)))) (fun i _ ↦ sq_nonneg (y₀ i))]
    _ = _ := by ring

theorem exists_crossoverRankOneMixedRadialComparison {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ ε C K ρ : ℝ, 0 < ε ∧ 0 < C ∧ 0 < K ∧ 0 < ρ ∧ ρ < 1 ∧ ∃ W₀ : ℕ,
      ∀ w ≥ W₀, ∀ l : ℕ, 3 ≤ l+1 → ∀ a : ℂ, δ ≤ 1-‖a‖^2 →
      ∀ (b y : Fin (l+1) → ℝ) (D : Finset (Fin (l+1))),
      (∑ i, b i)=0 → (∀ i ∉ D, |b i|≤ε ∧ |y i|≤ε) →
      let b₀ := crossoverCutScalarIncrements D b
      let y₀ := crossoverCutScalarIncrements D y
      let R₀ := crossoverRankOneRadialMeanField w (‖a‖^2) y₀
      let A := crossoverRankOneLocalGauged b₀ y₀ R₀ a
      (∀ i, ‖R₀ i‖≤4) ∧
      (∀ i : Fin (l+1), (finRotate (l+1)).symm i ∉ D → i ∉ D →
        ‖crossoverRankOneRadialMeanField w (‖a‖^2) y i‖≤4) ∧
      IsUnit A.det ∧ ‖A⁻¹‖≤K ∧ ‖A.det‖≤‖(ginibreRingGaugedAugmentedFlat l 1 a).det‖*
        Real.exp (C*((∑ i ∈ D, |b i|)+(∑ i, (b₀ i)^2)+(∑ i, (y₀ i)^2)+((l+1:ℕ):ℝ)*ρ^(w+1))) := by
  obtain ⟨ε,d,C,K,ρ,hε,hd,hC,hK,hρ,hρ',N,H⟩ :=
    exists_crossoverRankOneTwoEnergyDefectRadialComparison hδ hδ₁
  refine ⟨ε,C,K,ρ,hε,hC,hK,hρ,hρ',N,?_⟩
  intro w hw l hl a ha b y D hb hGood
  have hGap : |‖a‖^2-‖a‖^2|≤d := by simpa only [sub_self,abs_zero] using hd.le
  simpa only [sub_self,abs_zero,zero_add] using
    H w hw l hl a a ha ha hGap b y D hb hGood

end NHBandPoisson
