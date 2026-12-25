module

public import NHBandPoisson.GinibreBandDiskCountLowerTail
public import NHBandPoisson.WindowEigenlineFailureProbability

/-! When the microscopic disk contains enough eigenvalues, every
eigenline with one of the first few distance ranks lies in that disk. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Metric Set

namespace NHBandPoisson

variable {W L : ℕ}

def ginibreCloserEigenvalueCount (a z : ℂ) (A : BandMatrix W L) : ℕ :=
  finitePointWindowCount (orderedEigenvalues A) (ball a ‖z-a‖)

def ginibreNearestEigenlineFailures (m : ℕ) (a : ℂ) (S : Set (BandMatrix W L)) : Set (BandMatrix W L) :=
  {A | ∃ j,ginibreCloserEigenvalueCount a (indexedRightEigenpair j A).1 A<m ∧ (indexedRightEigenpair j A).2∉S} ∪
  {A | ∃ j,ginibreCloserEigenvalueCount a (indexedLeftEigenpair j A).1 A<m ∧ (indexedLeftEigenpair j A).2∉S}

private theorem ginibreUnfoldedDisk_mem_iff {s : ℝ} (hs : 0<s) {R : ℝ} (a w : ℂ) :
    (s:ℂ)*(w-a)∈closedBall 0 R ↔ w∈closedBall a (R/s) := by
  rw [mem_closedBall,dist_zero_right,mem_closedBall,dist_eq_norm,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hs,le_div_iff₀ hs,mul_comm s]

theorem ginibreNearestEigenlineFailures_subset_disk {s : ℝ} (hs : 0<s) (R : ℝ) (a : ℂ) (m : ℕ)
    (S : Set (BandMatrix W L)) :
    ginibreNearestEigenlineFailures m a S⊆
      {A | scaledBandWindowCount s a (closedBall (0:ℂ) R) A<m} ∪
      eigenlineWindowFailures (closedBall a (R/s)) S := by
  let B := closedBall a (R/s)
  let D := closedBall (0:ℂ) R
  intro A hA
  by_cases hCount : scaledBandWindowCount s a D A<m
  · exact Or.inl hCount
  · apply Or.inr
    have hNear (z : ℂ) (hz : ginibreCloserEigenvalueCount a z A<m) : z∈B := by
      by_contra h
      have hDist : R/s<‖z-a‖ := by
        have hn : ¬ ‖z-a‖≤R/s := by simpa only [B,mem_closedBall,dist_eq_norm] using h
        exact lt_of_not_ge hn
      have hSub : scaledBandWindowCount s a D A≤ginibreCloserEigenvalueCount a z A := by
        unfold scaledBandWindowCount ginibreCloserEigenvalueCount finitePointWindowCount
        apply Finset.card_le_card
        intro j hj
        simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hj ⊢
        have hB := (ginibreUnfoldedDisk_mem_iff hs a (orderedEigenvalues A j)).mp hj
        rw [mem_closedBall,dist_eq_norm] at hB
        exact mem_ball.mpr (by rw [dist_eq_norm]; exact hB.trans_lt hDist)
      exact hCount (hSub.trans_lt hz)
    rcases hA with ⟨j,hj,hS⟩|⟨j,hj,hS⟩
    · exact Or.inl ⟨j,hNear _ hj,hS⟩
    · exact Or.inr ⟨j,hNear _ hj,hS⟩

theorem measureReal_ginibreNearestEigenlineFailures_le {s : ℝ} (hs : 0<s) (R : ℝ) (a : ℂ) (m : ℕ)
    (S : Set (BandMatrix W L)) :
    (matrixLaw W L).real (ginibreNearestEigenlineFailures m a S)≤
      (matrixLaw W L).real {A | scaledBandWindowCount s a (closedBall (0:ℂ) R) A<m}+
      (matrixLaw W L).real (eigenlineWindowFailures (closedBall a (R/s)) S) :=
  (measureReal_mono (ginibreNearestEigenlineFailures_subset_disk hs R a m S)).trans (measureReal_union_le _ _)

end NHBandPoisson
