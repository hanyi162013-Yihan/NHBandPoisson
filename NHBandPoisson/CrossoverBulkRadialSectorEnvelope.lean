module

public import NHBandPoisson.CrossoverBulkRadialDefectTransport
public import NHBandPoisson.CrossoverBulkWeightedWishartSectors

/-! The radial factors in the determinant estimate can be transported to
the rectangular Wishart sites. Only the fixed and exceptional rows pay
polynomial costs. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped BigOperators ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem mem_crossoverWishartRadiusDefectSites {r : ℝ} (S : J→M) (i : J) :
    i∈crossoverWishartRadiusDefectSites r S ↔ r<‖S i-1‖ := by
  simp [crossoverWishartRadiusDefectSites,crossoverWishartRadiusDefect]

theorem ginibreWishartFieldClippedOperatorEnergy_le_radiusClip (s : ℝ) (S : J→M) :
    ginibreWishartFieldClippedOperatorEnergy S ≤
      ginibreWishartFieldClippedOperatorEnergy (crossoverWishartRadiusClip s S)+
        (crossoverWishartRadiusDefectSites s S).card := by
  classical
  unfold ginibreWishartFieldClippedOperatorEnergy
  let E := crossoverWishartRadiusDefectSites s S
  have hCard : (E.card:ℝ)=∑ i : J, if i∈E then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp [show Finset.univ.filter (·∈E)=E by ext; simp]
  change _ ≤ _ + (E.card:ℝ)
  rw [hCard,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i∈E
  · rw [ite_eq_left hi,show crossoverWishartRadiusClip s S i=1 from
      ite_eq_left ((mem_crossoverWishartRadiusDefectSites S i).mp hi)]
    simp only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0), min_eq_right zero_le_one,zero_add]
    exact min_le_left _ _
  · rw [ite_eq_right hi,show crossoverWishartRadiusClip s S i=S i from
      ite_eq_right (fun h ↦ hi ((mem_crossoverWishartRadiusDefectSites S i).mpr h)),add_zero]

set_option maxHeartbeats 4300000 in
theorem crossoverBulkRadialSectorEnvelope (hk : 0<k) (R S Ξ : J→M)
    (D : Finset J) {r K : ℝ} (hr : 0≤r) (hK : 1≤K) (p : ℕ)
    (hShift : ∀ i∉D, ‖Ξ i‖≤r/2) (hR : ∀ i∉D,R i=S i+Ξ i)
    (hNorm : ∀ i,1+‖R i‖≤K*(1+‖S i‖)) :
    let E := crossoverWishartRadiusDefectSites (r/2) S
    let B := D∪E
    let V := crossoverWishartRadiusDefectSites r R
    V⊆B ∧
    ginibreWishartFieldClippedOperatorEnergy R ≤
      2*ginibreWishartFieldClippedOperatorEnergy (crossoverWishartRadiusClip (r/2) S) +
        2*(∑ i∈Finset.univ \ B,‖Ξ i‖^2) + 3*(B.card:ℝ) ∧
    |ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r R)| ≤
      |ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip (r/2) S)| +
        (∑ i∈Finset.univ \ B,|(Ξ i).trace.re|) + ((3/2:ℝ)*(k:ℝ)*r)*(B.card:ℝ) ∧
    (∏ i∈V,(1+‖R i‖)^p) ≤ (K*(2+r/2))^(p*B.card) * ∏ i∈E,(1+‖S i‖)^p := by
  classical
  let _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  intro E B V
  have hBase (i : J) (hi : i∉E) : ‖S i-1‖≤r/2 :=
    le_of_not_gt (fun h ↦ hi ((mem_crossoverWishartRadiusDefectSites S i).mpr h))
  obtain ⟨hV,hEnergy,hTrace⟩ := crossoverBulkRadialDefectTransport R S Ξ B hr
    (fun i hi ↦ hBase i (fun h ↦ hi (Finset.mem_union_right _ h)))
    (fun i hi ↦ hShift i (fun h ↦ hi (Finset.mem_union_left _ h)))
    (fun i hi ↦ hR i (fun h ↦ hi (Finset.mem_union_left _ h)))
  refine ⟨hV,?_,hTrace,?_⟩
  · have hE := ginibreWishartFieldClippedOperatorEnergy_le_radiusClip (r/2) S
    have hCard : (E.card:ℝ)≤B.card := by
      exact_mod_cast Finset.card_le_card (fun i hi ↦ Finset.mem_union_right D hi : E⊆B)
    linarith only [hEnergy,hE,hCard]
  · let b := K*(2+r/2)
    let f (i : J) := if i∈E then (1+‖S i‖)^p else 1
    have hb : 1≤b := by
      unfold b
      nlinarith only [hr,hK,mul_nonneg (sub_nonneg.mpr hK) hr]
    have hf (i : J) : 1≤f i := by
      by_cases hi : i∈E
      · rw [show f i=(1+‖S i‖)^p from ite_eq_left hi]
        exact one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
      · exact le_of_eq (ite_eq_right hi).symm
    have hBound (i : J) : (1+‖R i‖)^p≤b^p*f i := by
      by_cases hi : i∈E
      · rw [show f i=(1+‖S i‖)^p from ite_eq_left hi,← mul_pow]
        apply pow_le_pow_left₀ (by positivity)
        refine (hNorm i).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        unfold b
        exact le_mul_of_one_le_right (zero_le_one.trans hK) (by linarith only [hr])
      · rw [show f i=1 from ite_eq_right hi,mul_one]
        apply pow_le_pow_left₀ (by positivity)
        refine (hNorm i).trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hK))
        have hn : ‖S i‖≤r/2+1 := by
          have he : S i=(S i-1)+1 := by abel
          nth_rewrite 1 [he]
          exact (norm_add_le _ _).trans (by rw [norm_one]; gcongr; exact hBase i hi)
        linarith only [hn]
    calc
      _ ≤ ∏ i∈V,b^p*f i := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun i _ ↦ hBound i)
      _ ≤ ∏ i∈B,b^p*f i := Finset.prod_le_prod_of_subset_of_one_le₀ hV
        (fun i _ ↦ mul_nonneg (pow_nonneg (zero_le_one.trans hb) _) (zero_le_one.trans (hf i)))
        (fun i _ _ ↦ one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb) (hf i))
      _ = _ := by
        rw [Finset.prod_mul_distrib,Finset.prod_const,← pow_mul]
        congr 1
        unfold f
        rw [← Finset.prod_filter]
        congr 1
        ext i
        simp only [B,Finset.mem_filter,Finset.mem_union]
        tauto

theorem measurableSet_crossoverWishartRadiusDefectSector (r : ℝ) (E : Finset J) :
    MeasurableSet {S : J→M | crossoverWishartRadiusDefectSites r S=E} := by
  have heq : {S : J→M | crossoverWishartRadiusDefectSites r S=E} =
      ⋂ i : J, {S : J→M | i∈crossoverWishartRadiusDefectSites r S ↔ i∈E} := by
    ext S
    simp only [Set.mem_ofPred_eq,Set.mem_iInter]
    exact ⟨fun h i ↦ h ▸ Iff.rfl,Finset.ext⟩
  rw [heq]
  apply MeasurableSet.iInter
  intro i
  simp only [mem_crossoverWishartRadiusDefectSites]
  have h : MeasurableSet {S : J→M | r<‖S i-1‖} :=
    measurableSet_lt measurable_const ((measurable_pi_apply i).sub_const _).norm
  by_cases hi : i∈E
  · simpa only [hi,iff_true] using h
  · rw [show {S : J→M | r < ‖S i-1‖ ↔ i∈E} = {S : J→M | r < ‖S i-1‖}ᶜ by
      ext S
      simp [hi]]
    exact h.compl

set_option maxHeartbeats 3000000 in
theorem crossoverBulkDamagedRadialPenalty_mul_prod_le_sector (n p : ℕ) {r c : ℝ} (hc : 0≤c)
    (A E : Finset J) (S : J→M) (hE : crossoverWishartRadiusDefectSites r S=E) :
    (∏ i∈A,crossoverBulkDamagedRadialPenalty n r c (S i)) *
      (∏ i∈E,ENNReal.ofReal ((1+‖S i‖)^p)) ≤ ∏ i∈E,crossoverBulkWishartTailMark n p r c (S i) := by
  classical
  let f (i : J) := crossoverBulkDamagedRadialPenalty n r c (S i)
  have hmem (i : J) : i∈E ↔ r<‖S i-1‖ :=
    hE ▸ mem_crossoverWishartRadiusDefectSites S i
  have h₁ (i : J) : 1≤f i := by
    unfold f crossoverBulkDamagedRadialPenalty
    split_ifs
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (by positivity))
    · exact le_rfl
  have hA : (∏ i∈A,f i)=(∏ i∈A∩E,f i) := by
    refine (Finset.prod_sdiff (Finset.inter_subset_left (s₁:=A) (s₂:=E)) (f:=f)).symm.trans ?_
    rw [show (∏ i∈A \ (A∩E),f i)=1 from Finset.prod_eq_one fun i hi ↦ by
      have hn : i∉E := fun h ↦ (Finset.mem_sdiff.mp hi).2
        (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hi).1,h⟩)
      exact ite_eq_right (fun h ↦ hn ((hmem i).mpr h)),one_mul]
  have hProd (i : J) (hi : i∈E) :
      crossoverBulkWishartTailMark n p r c (S i) = f i*ENNReal.ofReal ((1+‖S i‖)^p) := by
    unfold crossoverBulkWishartTailMark
    exact indicator_of_mem (show S i∈{T : M | r<‖T-1‖} from (hmem i).mp hi) _
  change (∏ i∈A,f i)*(∏ i∈E,ENNReal.ofReal ((1+‖S i‖)^p))≤
    ∏ i∈E,crossoverBulkWishartTailMark n p r c (S i)
  rw [hA,Finset.prod_congr rfl hProd,Finset.prod_mul_distrib]
  exact mul_le_mul' (Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
    (fun i _ _ ↦ h₁ i)) le_rfl

end NHBandPoisson
