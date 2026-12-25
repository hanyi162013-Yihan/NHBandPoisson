module

public import NHBandPoisson.CrossoverArcLatticePartition
public import NHBandPoisson.CrossoverFullRingShiftedCounts

/-! The disjoint partition supplies the full-ring profile. The
independently shifted closed arcs can use that partition's cores
even when their boundary sites overlap. -/

@[expose] public noncomputable section

open Polynomial Set
open scoped BigOperators

namespace NHBandPoisson

variable {W L : ℕ}
local notation "S" => Site W L
local notation "M" => BandMatrix W L

theorem norm_crossoverArcEndpointTrace_closed_partition_middle_difference_le
    {J : Type*} [Fintype J] (U : Finset S) (B V C K : J→Finset S)
    (hBU : ∀ j,B j⊆U) (hCK : ∀ j,C j⊆K j) (hKB : ∀ j,K j⊆B j) (hKV : ∀ j,K j⊆V j)
    (hDis : Pairwise (fun i j ↦ Disjoint (B i) (B j))) (hCov : ∀ i∈U,∃ j,i∈B j)
    (X : M) (H : S→ℂ) (P : J→S→ℂ) (hCore : ∀ j i,i∈K j → P j i=H i) (ε : ℂ) (f : ℂ→ℂ) :
    let t (A R : Finset S) (g : S→ℂ) := crossoverArcEndpointTrace A X g (crossoverArcSiteIndicator R) ε f
    ‖t U U H-(∑ j,t (V j) (V j) (P j))‖≤
      ∑ j,(‖t U (C j) H-t (K j) (C j) H‖+
        ‖t (V j) (C j) (P j)-t (K j) (C j) (P j)‖+
        ‖t U (B j \ C j) H‖+‖t (V j) (V j \ C j) (P j)‖) := by
  intro t
  have hSum : t U U H=∑ j,t U (B j) H := by
    change crossoverArcEndpointTrace U X H (crossoverArcSiteIndicator U) ε f=_
    rw [← show (fun i ↦ ∑ j,crossoverArcSiteIndicator (B j) i)=crossoverArcSiteIndicator U
      from funext (sum_crossoverArcSiteIndicator_partition U B hBU hDis hCov)]
    exact crossoverArcEndpointTrace_sum_marks _ _ _ _ _ _
  have hSplit (A B C : Finset S) (hg : C⊆B) (g : S→ℂ) :
      t A B g=t A C g+t A (B \ C) g := by
    change crossoverArcEndpointTrace A X g (crossoverArcSiteIndicator B) ε f=_
    rw [crossoverArcSiteIndicator_core_add_rim B C hg]
    exact crossoverArcEndpointTrace_add_mark _ _ _ _ _ _ _
  rw [hSum,← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hEq : t (K j) (C j) (P j)=t (K j) (C j) H :=
    crossoverArcEndpointTrace_congr_profile _ _ _ _ (hCore j) _ _ _
  rw [hSplit U (B j) (C j) ((hCK j).trans (hKB j)),hSplit (V j) (V j) (C j) ((hCK j).trans (hKV j)),hEq]
  have he :
      t U (C j) H+t U (B j \ C j) H-(t (V j) (C j) (P j)+t (V j) (V j \ C j) (P j))=
        (t U (C j) H-t (K j) (C j) H)+(-(t (V j) (C j) (P j)-t (K j) (C j) H))+
          t U (B j \ C j) H+(-t (V j) (V j \ C j) (P j)) := by abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [norm_neg]))
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact (norm_add_le _ _).trans_eq (by rw [norm_neg])

theorem norm_crossoverArcEndpointTrace_closed_partition_difference_le
    {J : Type*} [Fintype J] (U : Finset S) (B V C : J→Finset S)
    (hBU : ∀ j,B j⊆U) (hCB : ∀ j,C j⊆B j) (hCV : ∀ j,C j⊆V j)
    (hDis : Pairwise (fun i j ↦ Disjoint (B i) (B j))) (hCov : ∀ i∈U,∃ j,i∈B j)
    (X : M) (H : S→ℂ) (P : J→S→ℂ) (hCore : ∀ j i,i∈C j → P j i=H i) (ε : ℂ) (f : ℂ→ℂ) :
    let t (A R : Finset S) (g : S→ℂ) := crossoverArcEndpointTrace A X g (crossoverArcSiteIndicator R) ε f
    ‖t U U H-(∑ j,t (V j) (V j) (P j))‖≤
      ∑ j,(‖t U (C j) H-t (C j) (C j) H‖+
        ‖t (V j) (C j) (P j)-t (C j) (C j) (P j)‖+
        ‖t U (B j \ C j) H‖+‖t (V j) (V j \ C j) (P j)‖) := by
  exact norm_crossoverArcEndpointTrace_closed_partition_middle_difference_le U B V C C hBU
    (fun _ ↦ Finset.Subset.refl _) hCB hCV hDis hCov X H P hCore ε f

set_option maxHeartbeats 1300000 in
theorem crossoverCountVectorCost_fullRingShifted_le_middleRestrictionTerms
    {I J : Type*} [Fintype I] [Fintype J]
    (B V C K : J → Finset (Fin L)) (hCK : ∀ j,C j⊆K j) (hKB : ∀ j,K j⊆B j) (hKV : ∀ j,K j⊆V j)
    (hDis : Pairwise (fun i j ↦ Disjoint (B i) (B j))) (hCov : ∀ b,∃ j,b∈B j)
    (X : M) (t : J → ℂ) (ε : ℂ) (D : I → Set ℂ)
    (hSep : (crossoverRingArcPencilPolynomial Finset.univ X (fun b ↦ -crossoverArcShiftProfile B t b) ε).Separable)
    (hSepArc : ∀ j,(crossoverRingArcPencilPolynomial (V j)
      (crossoverArcAddGaussianShift (V j) (ε*t j,X)) 0 ε).Separable) :
    let U := (Finset.univ : Finset (Fin L)).product (Finset.univ : Finset (Fin W))
    let A (R : Finset (Fin L)) := R.product (Finset.univ : Finset (Fin W))
    let F i := (D i).indicator (fun _ ↦ (1:ℂ))
    let H (b : S) := crossoverArcShiftProfile B t b.1
    let P (j : J) (_ : S) := t j
    let T (Q R : Finset S) (g : S→ℂ) (i : I) :=
      crossoverArcEndpointTrace Q X g (crossoverArcSiteIndicator R) ε (F i)
    crossoverCountVectorCost
      (fun i ↦ crossoverArcWindowEquationCount Finset.univ X (fun b ↦ -crossoverArcShiftProfile B t b) ε (D i))
      (sumCountVectors (fun j i ↦ crossoverArcShiftedWindowCount (V j) 0 ε (D i) (X,t j))) ≤
    ∑ i,∑ j, (‖T U (A (C j)) H i-T (A (K j)) (A (C j)) H i‖+
      ‖T (A (V j)) (A (C j)) (P j) i-T (A (K j)) (A (C j)) (P j) i‖+
      ‖T U (A (B j) \ A (C j)) H i‖+
      ‖T (A (V j)) (A (V j) \ A (C j)) (P j) i‖) := by
  intro U A F H P T
  have hLift {B C : Finset (Fin L)} (h : C⊆B) : A C⊆A B :=
    fun _ hz ↦ Finset.mem_product.mpr ⟨h (Finset.mem_product.mp hz).1,Finset.mem_univ _⟩
  have hBU (j : J) : A (B j)⊆U := by simp [U]
  have hBD : Pairwise (fun i j ↦ Disjoint (A (B i)) (A (B j))) := by
    intro i j hij
    rw [Finset.disjoint_left]
    exact fun z hz hz' ↦ Finset.disjoint_left.mp (hDis hij)
      (Finset.mem_product.mp hz).1 (Finset.mem_product.mp hz').1
  have hBC : ∀ z∈U,∃ j,z∈A (B j) := fun z _ ↦ by
    obtain ⟨j,hj⟩ := hCov z.1
    exact ⟨j,Finset.mem_product.mpr ⟨hj,Finset.mem_univ _⟩⟩
  have hCore (j : J) (i : S) (hi : i∈A (K j)) : P j i=H i :=
    (crossoverArcShiftProfile_eq_of_mem B hDis t (hKB j (Finset.mem_product.mp hi).1)).symm
  have hFull (i : I) : T U U H i =
      (crossoverArcWindowEquationCount Finset.univ X (fun b ↦ -crossoverArcShiftProfile B t b) ε (D i):ℂ) := by
    have hProfile : (fun b : Fin L ↦ -(if b∈(Finset.univ : Finset (Fin L)) then crossoverArcShiftProfile B t b else 0))=
        fun b ↦ -crossoverArcShiftProfile B t b := by simp
    have ht := crossoverArcEndpointTrace_indicator_window_eq_count Finset.univ X (crossoverArcShiftProfile B t)
      ε (D i) (hProfile.symm ▸ hSep)
    simpa only [hProfile] using ht
  have hArc (i : I) (j : J) : T (A (V j)) (A (V j)) (P j) i =
        (crossoverArcShiftedWindowCount (V j) 0 ε (D i) (X,t j):ℂ) :=
    crossoverArcEndpointTrace_indicator_window_eq_shiftedCount _ _ _ _ _ (fun _ _ ↦ rfl) _ (hSepArc j)
  unfold crossoverCountVectorCost
  apply Finset.sum_le_sum
  intro i _
  have hi := norm_crossoverArcEndpointTrace_closed_partition_middle_difference_le U (A ∘ B) (A ∘ V) (A ∘ C) (A ∘ K)
    hBU (fun j ↦ hLift (hCK j)) (fun j ↦ hLift (hKB j)) (fun j ↦ hLift (hKV j)) hBD hBC X H P hCore ε (F i)
  change ‖T U U H i-(∑ j,T (A (V j)) (A (V j)) (P j) i)‖≤_ at hi
  simp only [hFull i,hArc i] at hi
  have hCast (a b : ℕ) : ‖(a:ℂ)-(b:ℂ)‖=|(a:ℝ)-(b:ℝ)| := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  simpa only [sumCountVectors, T, Function.comp_apply, ← Nat.cast_sum,hCast] using hi

set_option maxHeartbeats 1300000 in
theorem crossoverCountVectorCost_fullRingShifted_le_closedRestrictionTerms
    {I J : Type*} [Fintype I] [Fintype J]
    (B V C : J → Finset (Fin L)) (hCB : ∀ j,C j⊆B j) (hCV : ∀ j,C j⊆V j)
    (hDis : Pairwise (fun i j ↦ Disjoint (B i) (B j))) (hCov : ∀ b,∃ j,b∈B j)
    (X : M) (t : J → ℂ) (ε : ℂ) (D : I → Set ℂ)
    (hSep : (crossoverRingArcPencilPolynomial Finset.univ X (fun b ↦ -crossoverArcShiftProfile B t b) ε).Separable)
    (hSepArc : ∀ j,(crossoverRingArcPencilPolynomial (V j)
      (crossoverArcAddGaussianShift (V j) (ε*t j,X)) 0 ε).Separable) :
    let U := (Finset.univ : Finset (Fin L)).product (Finset.univ : Finset (Fin W))
    let A (R : Finset (Fin L)) := R.product (Finset.univ : Finset (Fin W))
    let F i := (D i).indicator (fun _ ↦ (1:ℂ))
    let H (b : S) := crossoverArcShiftProfile B t b.1
    let P (j : J) (_ : S) := t j
    let T (Q R : Finset S) (g : S→ℂ) (i : I) :=
      crossoverArcEndpointTrace Q X g (crossoverArcSiteIndicator R) ε (F i)
    crossoverCountVectorCost
      (fun i ↦ crossoverArcWindowEquationCount Finset.univ X (fun b ↦ -crossoverArcShiftProfile B t b) ε (D i))
      (sumCountVectors (fun j i ↦ crossoverArcShiftedWindowCount (V j) 0 ε (D i) (X,t j))) ≤
    ∑ i,∑ j, (‖T U (A (C j)) H i-T (A (C j)) (A (C j)) H i‖+
      ‖T (A (V j)) (A (C j)) (P j) i-T (A (C j)) (A (C j)) (P j) i‖+
      ‖T U (A (B j) \ A (C j)) H i‖+
      ‖T (A (V j)) (A (V j) \ A (C j)) (P j) i‖) := by
  exact crossoverCountVectorCost_fullRingShifted_le_middleRestrictionTerms B V C C
    (fun _ ↦ Finset.Subset.refl _) hCB hCV hDis hCov X t ε D hSep hSepArc

end NHBandPoisson
