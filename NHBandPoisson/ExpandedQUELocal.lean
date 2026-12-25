module

public import NHBandPoisson.ExpandedQUEVector

/-! One microscopic event includes the disk and the prescribed number of
nearest neighbours, for both sides and every representative of each unit line. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set Filter Metric
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

/-- Both errors are tight at scale √N/W, uniformly over the disk centre.
For the nearest eigenvalues the condition includes every tie at rank m. -/
theorem expandedQUE_local {W L : ℕ → ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ) / ginibreUnfoldingScale (W n) (L n)) atTop atTop)
    (A : ∀ n, BandMatrix (W n) (L n)) (hA : ∀ n, (A n).IsHermitian)
    (hOp : ∀ n, ‖A n‖ ≤ 1) (R : ℝ) (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ K > 0, ∀ᶠ n in atTop, ∀ a ∈ bulk δ,
      ∃ E : Set (BandMatrix (W n) (L n)), MeasurableSet E ∧
        (matrixLaw (W n) (L n)).real Eᶜ ≤ ε ∧
        ∀ X ∈ E, ∀ z : ℂ,
          ‖z-a‖ ≤ R / ginibreUnfoldingScale (W n) (L n) ∨
            ginibreCloserEigenvalueCount a z X < m →
          ∀ v : BandVector (W n) (L n), totalMass v = 1 →
          RightEigenpair X z v ∨ LeftEigenpair X z v →
          relativeBlockError v + ‖expandedQUEForm (A n) v‖ ≤
            K * ginibreCorrelationErrorScale (W n) (L n) := by
  obtain ⟨w,rfl⟩ : ∃ w : ℕ → ℕ, W = fun n ↦ 1+w n :=
    ⟨fun n ↦ W n-1,funext fun n ↦ (Nat.add_sub_of_le (hW n)).symm⟩
  obtain ⟨l,rfl⟩ : ∃ l : ℕ → ℕ, L = fun n ↦ l n+1 :=
    ⟨fun n ↦ L n-1,funext fun n ↦ (Nat.sub_add_cancel (by have := hL n; omega)).symm⟩
  have hL' : ∀ᶠ n in atTop, 3 ≤ l n+1 := Eventually.of_forall fun n ↦ le_trans (by decide) (hL n)
  obtain ⟨t,ht,H⟩ := ginibreMicroscopicQUE_tight hδ hδ'.le hWide hL' A hA hOp
    (max 1 R) (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (half_pos hε)
  obtain ⟨u,hu,G⟩ := ginibreNearestQUE_tight hδ hδ'.le hWide hL' A hA hOp m _ (half_pos hε)
  refine ⟨2 * max t u,by positivity,?_⟩
  filter_upwards [H,G] with n h g a ha
  let s := ginibreCorrelationErrorScale (1+w n) (l n+1)
  let d := ginibreUnfoldingScale (1+w n) (l n+1)
  have hd : 0 < d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos (hW n) (Nat.succ_pos _)))
  have hs : 0 ≤ s := div_nonneg hd.le (Nat.cast_nonneg _)
  have hScale : s = Real.sqrt ((l n + 1:ℝ)/(1+w n:ℕ)) := by
    unfold s
    rw [ginibreCorrelationErrorScale_eq_sqrt_ratio (hW n),Nat.cast_succ]
  obtain ⟨E,hE,hProb,hAll⟩ := expandedQUE_good_event (hW n) a m
    (closedBall a (max 1 R / d)) measurableSet_closedBall (A n) (hA n) (t*s) (u*s)
  refine ⟨E,hE,hProb.trans ?_,?_⟩
  · rw [hScale]
    exact (add_le_add (h a ha) (g a ha)).trans_eq (add_halves ε)
  intro X hX z hz v hv he
  have hz' : z ∈ closedBall a (max 1 R / d) ∨ ginibreCloserEigenvalueCount a z X < m := by
    rw [mem_closedBall,dist_eq_norm]
    exact hz.imp_left fun h ↦ h.trans (div_le_div_of_nonneg_right (le_max_right _ _) hd.le)
  refine (hAll X hX z hz' v hv he).trans_eq ?_
  rw [← max_mul_of_nonneg _ _ hs, ← mul_assoc]

end NHBandPoisson
