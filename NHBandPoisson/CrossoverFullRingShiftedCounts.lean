module

public import NHBandPoisson.CrossoverArcEndpointCounts
public import NHBandPoisson.CrossoverArcShiftedCountTransport

/-! The reduction of the full-ring window discrepancy to the core and
rim cofactor traces, for a partition with piecewise constant shifts. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Polynomial Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {W L : ℕ} {I J : Type*} [Fintype I] [Fintype J]
local notation "S" => Site W L
local notation "M" => BandMatrix W L

def crossoverArcShiftProfile (B : J → Finset (Fin L)) (t : J → ℂ) (b : Fin L) : ℂ :=
  ∑ j,if b∈B j then t j else 0

theorem crossoverArcShiftProfile_eq_of_mem
    (B : J → Finset (Fin L)) (hDis : Pairwise (fun i j ↦ Disjoint (B i) (B j)))
    (t : J → ℂ) {j : J} {b : Fin L} (hb : b∈B j) :
    crossoverArcShiftProfile B t b=t j := by
  classical
  unfold crossoverArcShiftProfile
  rw [Finset.sum_eq_single j]
  · simp [hb]
  · intro j' _ hj'
    have h : b∉B j' := fun hb' ↦ Finset.disjoint_left.mp (hDis hj') hb' hb
    simp [h]
  · simp

set_option maxHeartbeats 1200000 in
theorem crossoverCountVectorCost_fullRingShifted_le_restrictionTerms
    (B C : J → Finset (Fin L)) (hCB : ∀ j,C j⊆B j)
    (hDis : Pairwise (fun i j ↦ Disjoint (B i) (B j))) (hCov : ∀ b,∃ j,b∈B j)
    (X : M) (t : J → ℂ) (ε : ℂ) (D : I → Set ℂ)
    (hSep : (crossoverRingArcPencilPolynomial Finset.univ X (fun b ↦ -crossoverArcShiftProfile B t b) ε).Separable)
    (hSepArc : ∀ j,(crossoverRingArcPencilPolynomial (B j)
      (crossoverArcAddGaussianShift (B j) (ε*t j,X)) 0 ε).Separable) :
    let U := (Finset.univ : Finset (Fin L)).product (Finset.univ : Finset (Fin W))
    let V j := (B j).product (Finset.univ : Finset (Fin W))
    let A j := (C j).product (Finset.univ : Finset (Fin W))
    let F i := (D i).indicator (fun _ ↦ (1:ℂ))
    let H (b : S) := crossoverArcShiftProfile B t b.1
    let w j := crossoverArcSiteIndicator (A j)
    let e j := crossoverArcSiteIndicator (V j\A j)
    crossoverCountVectorCost
      (fun i ↦ crossoverArcWindowEquationCount Finset.univ X (fun b ↦ -crossoverArcShiftProfile B t b) ε (D i))
      (sumCountVectors (fun j i ↦ crossoverArcShiftedWindowCount (B j) 0 ε (D i) (X,t j))) ≤
    ∑ i,∑ j, (‖crossoverArcRestrictionTrace U (V j) X H (w j) ε 0 (F i) 1-
      crossoverArcRestrictionTrace U (V j) X H (w j) ε 0 (F i) 0‖+
      ‖crossoverArcEndpointTrace U X H (e j) ε (F i)‖+
      ‖crossoverArcEndpointTrace (V j) X H (e j) ε (F i)‖) := by
  intro U V A F H w e
  have hVU (j : J) : V j⊆U := by simp [U]
  have hAV (j : J) : A j⊆V j := by
    intro x hx
    exact Finset.mem_product.mpr ⟨hCB j (Finset.mem_product.mp hx).1,Finset.mem_univ _⟩
  have hVD : Pairwise (fun i j ↦ Disjoint (V i) (V j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    exact fun x hx hx' ↦ Finset.disjoint_left.mp (hDis hij) (Finset.mem_product.mp hx).1 (Finset.mem_product.mp hx').1
  have hVC : ∀ x∈U,∃ j,x∈V j := fun x _ ↦ by
    obtain ⟨j,hj⟩ := hCov x.1
    exact ⟨j,Finset.mem_product.mpr ⟨hj,Finset.mem_univ _⟩⟩
  have hFull (i : I) :
      crossoverArcEndpointTrace U X H (crossoverArcSiteIndicator U) ε (F i)=
        (crossoverArcWindowEquationCount Finset.univ X (fun b ↦ -crossoverArcShiftProfile B t b) ε (D i):ℂ) := by
    have hProfile : (fun b : Fin L ↦ -(if b∈(Finset.univ : Finset (Fin L)) then crossoverArcShiftProfile B t b else 0))=
        fun b ↦ -crossoverArcShiftProfile B t b := by simp
    have ht := crossoverArcEndpointTrace_indicator_window_eq_count Finset.univ X (crossoverArcShiftProfile B t)
      ε (D i) (hProfile.symm ▸ hSep)
    simpa only [hProfile] using ht
  have hArc (i : I) (j : J) :
      crossoverArcEndpointTrace (V j) X H (crossoverArcSiteIndicator (V j)) ε (F i)=
        (crossoverArcShiftedWindowCount (B j) 0 ε (D i) (X,t j):ℂ) :=
    crossoverArcEndpointTrace_indicator_window_eq_shiftedCount _ _ _ _ _
      (fun _ h ↦ crossoverArcShiftProfile_eq_of_mem B hDis t h) _ (hSepArc j)
  unfold crossoverCountVectorCost
  apply Finset.sum_le_sum
  intro i _
  have h := norm_crossoverArcEndpointTrace_partition_difference_le U V A hVU hAV hVD hVC X H ε (F i)
  change ‖crossoverArcEndpointTrace U X H (crossoverArcSiteIndicator U) ε (F i)-
    (∑ j,crossoverArcEndpointTrace (V j) X H (crossoverArcSiteIndicator (V j)) ε (F i))‖≤_ at h
  simp only [hFull i,hArc i] at h
  have hSwap (j : J) :
      ‖crossoverArcEndpointTrace U X H (w j) ε (F i)-crossoverArcEndpointTrace (V j) X H (w j) ε (F i)‖=
      ‖crossoverArcRestrictionTrace U (V j) X H (w j) ε 0 (F i) 1-
        crossoverArcRestrictionTrace U (V j) X H (w j) ε 0 (F i) 0‖ := by
    rw [crossoverArcRestrictionTrace_zero_eq_endpoint U (V j) (hVU j),
      crossoverArcRestrictionTrace_one_eq_endpoint U (V j) (hVU j),norm_sub_rev]
  have hCast (a b : ℕ) : ‖(a:ℂ)-(b:ℂ)‖=|(a:ℝ)-(b:ℝ)| := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  simp only [← Nat.cast_sum,hCast] at h
  refine h.trans_eq ?_
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← hSwap j]

end NHBandPoisson
