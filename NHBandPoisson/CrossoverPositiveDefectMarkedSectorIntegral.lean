module

public import NHBandPoisson.CrossoverPositiveDefectRetainedField

/-! The positive sector majorant factors through the defective and
retained coordinates with a nonnegative insertion on the latter. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {k n : ℕ}
local notation "J" => Fin (n+1)
local notation "K" => GinibreHermitianComponent (k+1)
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "Bad[" D "]" => (Finset.erase D (Fin.last n))
local notation "Good[" D "]" => {i : J // i ∉ insert (Fin.last n) D}

set_option maxHeartbeats 7500000 in
theorem lintegral_crossoverPositiveDefectSector_marked_le (D : Finset J) {q W δ ε r c a : ℝ}
    (hq : 0 ≤ q) (hW : 0 ≤ W) (hδ : 0 ≤ δ) (hBulk : q ≤ 1-δ)
    (hChart : ∀ x : X, ‖x‖ ≤ r →
      (∀ p : K, |ginibreHermitianTangentComponent x p| ≤ ε) ∧
      (c/2)*(∑ p : K, (ginibreHermitianTangentComponent x p)^2) ≤
        (δ/4)*crossoverPositiveDefectSiteCost x)
    (hGap : ∀ x : X, r < ‖x‖ → a ≤ crossoverPositiveDefectSiteCost x)
    (M : (J → X) → ℝ≥0∞) (hM : Measurable M) :
    (∫⁻ y : Fin n → X, ({y | crossoverPositiveDefectSet r y = D} : Set (Fin n → X)).indicator
      (fun y => crossoverPositiveClosedHaarWeight W q y *
        M (crossoverPositiveClippedCoordinates (ginibreFrameCloseCoordinates y) (insert (Fin.last n) D))) y) ≤
      ENNReal.ofReal (Real.exp (-(δ/4)*a*W*D.card)) *
        (∫⁻ y, crossoverPositiveDefectBadWeight (k := k) D δ W y) *
        (∫⁻ y, crossoverPositiveDefectRetainedWeight (k := k) D q c ε W y *
          M (crossoverPositiveRetainedField (insert (Fin.last n) D) y)) := by
  apply lintegral_crossoverPinnedPositiveDefectSplit_le D _ _ _ _
    (measurable_crossoverPositiveDefectBadWeight D δ W)
    ((measurable_crossoverPositiveDefectRetainedWeight D q c ε W).mul
      (hM.comp (measurable_crossoverPositiveRetainedField _)))
  intro y
  let S := {y : Fin n → X | crossoverPositiveDefectSet r y = D}
  by_cases hy : y ∈ S
  · rw [indicator_of_mem hy,← crossoverPositiveRetainedField_split]
    dsimp only [Pi.mul_apply,Function.comp_apply]
    rw [← mul_assoc]
    apply mul_le_mul' _ le_rfl
    let x := ginibreFrameCloseCoordinates y
    let Z := crossoverPinnedPositiveDefectSplit D y
    let E := insert (Fin.last n) D
    let P (i : J) := crossoverPositiveDefectSiteCost (x i)
    let d (i : J) := (if i ∈ D then δ*a/8 else 0) +
      (if i ∈ D.erase (Fin.last n) then (δ/8)*P i else 0)
    have hDE : D ⊆ E := Finset.subset_insert _ _
    have hSign (i : J) : i ∈ D ↔ r < ‖x i‖ := by
      change crossoverPositiveDefectSet r y = D at hy
      rw [← hy]
      simp only [crossoverPositiveDefectSet,Finset.mem_filter,Finset.mem_univ,true_and,x]
    have hI (i : J) (hi : i ∉ E) : ‖x i‖ ≤ r := le_of_not_gt (fun hz ↦ hi (hDE ((hSign i).2 hz)))
    have hB (i : J) (hi : i ∈ E) : d i ≤ (δ/4)*P i := by
      have h₀ : (if i ∈ D then δ*a/8 else 0) ≤ (δ/8)*P i := by
        split_ifs with h
        · have ht := mul_le_mul_of_nonneg_left (hGap (x i) ((hSign i).1 h))
            (show 0 ≤ δ/8 by positivity)
          change (δ/8)*a ≤ (δ/8)*P i at ht
          linarith only [ht]
        · exact mul_nonneg (by positivity) (crossoverPositiveDefectSiteCost_nonneg _)
      have h₁ : (if i ∈ D.erase (Fin.last n) then (δ/8)*P i else 0) ≤ (δ/8)*P i := by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (by positivity) (crossoverPositiveDefectSiteCost_nonneg _)
      exact (add_le_add h₀ h₁).trans_eq (by ring)
    have hAction := crossoverPositiveDefectSectorAction_le x E d hq hδ hBulk
      (fun i hi ↦ (hChart (x i) (hI i hi)).1) (fun i hi ↦ (hChart (x i) (hI i hi)).2) hB
    dsimp only at hAction
    let b := crossoverPositiveDefectZeroExtend E (fun i ↦ ginibreHermitianTangentComponent (Z.2 i))
    have hMask : crossoverPositiveDefectCoordinates E x = b := by
      funext p
      obtain ⟨i,j⟩ := p
      by_cases hi : i ∈ E
      · simp [crossoverPositiveDefectCoordinates,b,crossoverPositiveDefectZeroExtend,hi]
      · simp only [crossoverPositiveDefectCoordinates,b,crossoverPositiveDefectZeroExtend,
          ite_eq_right hi,dite_eq_right hi]
        have h := crossoverPinnedPositiveDefectSplit_closed_good D y (⟨i,hi⟩ : Good[D])
        exact congrArg (fun t : X ↦ ginibreHermitianTangentComponent t j) h.symm
    rw [hMask] at hAction
    have hE : D.erase (Fin.last n) ⊆ E := fun _ hi ↦ hDE (Finset.mem_of_mem_erase hi)
    have hSum : 2*(∑ i ∈ E, d i) = (δ/4)*a*D.card+
        (δ/4)*∑ i : Bad[D], crossoverPositiveDefectSiteCost (Z.1 i) := by
      have hB' (i : Bad[D]) : crossoverPositiveDefectSiteCost (Z.1 i) = P i.val := by
        rw [crossoverPinnedPositiveDefectSplit_closed_bad]
      have hAttach : (∑ i : Bad[D], P i.val) = ∑ i ∈ D.erase (Fin.last n), P i :=
        Finset.sum_attach _ P
      simp_rw [hB']
      unfold d
      rw [Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.sum_ite_mem,
        Finset.inter_eq_right.mpr hDE,Finset.inter_eq_right.mpr hE,
        Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,hAttach]
      ring
    rw [hSum] at hAction
    have hH := crossoverPinnedPositiveDefectSplit_sum D y ginibreFrameHaarLogDensity
    unfold crossoverPositiveClosedHaarWeight crossoverPositiveDefectBadWeight crossoverPositiveDefectRetainedWeight
    dsimp only
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hAction hW
    rw [hH,Finset.sum_sub_distrib,← Finset.mul_sum]
    linarith only [h]
  · rw [indicator_of_notMem hy]
    exact zero_le

end NHBandPoisson
