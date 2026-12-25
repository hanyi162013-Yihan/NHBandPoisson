module

public import NHBandPoisson.RevisedRingFiberTail

/-! Separate the count cutoff from the mass cutoff before estimating
the positive insertions at fixed mass. -/

@[expose] public noncomputable section

open Finset MeasureTheory Filter
open NHBandPoisson.RevisedOpen
open scoped ENNReal Fin.NatCast Fin.CommRing

namespace NHBandPoisson.RevisedRing

variable {k W n : ℕ} [NeZero n] {T U : ℝ} {z : ℂ} {ω : Position n}

def sumForced (a : Fin W) (z : ℂ) (μ : Fin (k+1) → ℝ) (G : Position (k+1) → ℝ) :=
  ∑ s ∈ transverseDiagonalSubsets a, forcedWeight z s * G (μ,forcedCount s)

def forcedRegular (W : ℕ) (z : ℂ) (T : ℝ) (ω : Position n) : Prop :=
  ∀ i, |(ω.2 i:ℝ) - W*‖z‖^2| ≤ T*columnEta W*W

def retainedAllocation (W : ℕ) (z : ℂ) (T : ℝ) : Position n → ℝ :=
  {u | forcedRegular W z T u}.indicator (observed W z (innerMask W z T (columnEta W)))

def allocationLoss (W : ℕ) (z : ℂ) (T : ℝ) (ω : Position n) : ℝ :=
  observed W z 1 ω - retainedAllocation W z T ω

theorem observed_nonneg (W : ℕ) (z : ℂ) (hn : 1<n) (hm : ∀ b, 0 < ω.1 b)
    {χ : Table (Fin n) → ℝ} (hχ : ∀ B, 0 ≤ χ B) :
    0 ≤ observed W z χ ω := by
  obtain ⟨hi,ht⟩ := mask_nonneg (W:=W) (z:=z) hn hm hχ
  exact add_nonneg hi ht

theorem observed_mono (W : ℕ) (z : ℂ) (hn : 1<n) (hm : ∀ b, 0 < ω.1 b)
    {χ ψ : Table (Fin n) → ℝ} (hχ : ∀ B, χ B ≤ ψ B) :
    observed W z χ ω ≤ observed W z ψ ω := by
  obtain ⟨hi,ht⟩ := mask_mono (W:=W) (z:=z) hn hm hχ
  exact add_le_add hi ht

theorem allocation_nonneg (hn : 1<n) (hm : ∀ b, 0 < ω.1 b) :
    0 ≤ allocationLoss W z T ω := by
  rw [allocationLoss,sub_nonneg,retainedAllocation]
  by_cases h : forcedRegular W z T ω
  · rw [Set.indicator_of_mem h]
    apply observed_mono W z hn hm
    intro B
    unfold innerMask RevisedOpen.sharp
    split <;> simp
  · rw [Set.indicator_of_notMem h]
    exact observed_nonneg W z hn hm (fun _ ↦ zero_le_one)

theorem exceptional_split (hn : 1<n) (hm : ∀ b, 0 < ω.1 b) (hT : T ≤ U)
    (hμ : ∀ b, |Real.log (ω.1 (b+1)) - Real.log (ω.1 b)| ≤ U * columnEta W) :
    exceptional W z U (columnEta W) ω ≤ allocationLoss W z T ω := by
  have hη : 0 ≤ columnEta W := Real.sqrt_nonneg _
  have hR := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT hη) (Nat.cast_nonneg W)
  unfold exceptional allocationLoss retainedAllocation
  apply sub_le_sub_left
  by_cases h : forcedRegular W z T ω
  · have hg : good W z U (columnEta W) ω := fun b ↦ ⟨hm b,hμ b,(h b).trans hR⟩
    rw [Set.indicator_of_mem h,Set.indicator_of_mem hg]
    apply observed_mono W z hn hm
    intro B
    unfold innerMask RevisedOpen.sharp
    split
    · next hb => exact (ite_eq_left (fun i j hij ↦ (hb i j hij).trans hR)).symm.le
    · split <;> simp
  · rw [Set.indicator_of_notMem h]
    by_cases hg : good W z U (columnEta W) ω
    · rw [Set.indicator_of_mem hg]
      exact observed_nonneg W z hn hm (fun _ ↦ sharp_nonneg _ _ _ _)
    · rw [Set.indicator_of_notMem hg]

theorem exceptional_le (hn : 1<n) (hm : ∀ b, 0 < ω.1 b) :
    exceptional W z T (columnEta W) ω ≤ observed W z 1 ω := by
  unfold exceptional
  apply sub_le_self
  by_cases h : good W z T (columnEta W) ω
  · rw [Set.indicator_of_mem h]
    exact observed_nonneg W z hn hm (fun _ ↦ sharp_nonneg _ _ _ _)
  · rw [Set.indicator_of_notMem h]

theorem joint_sum (i : Site W (k+1)) (z : ℂ) {G : Position (k+1) → ℝ}
    (hG : Measurable G) (hp : ∀ ω, (∀ b, 0 < ω.1 b) → 0 ≤ G ω) :
    (∫⁻ ω, ENNReal.ofReal (G ω) ∂jointMeasure i z) =
    ∫⁻ y in pinnedFreeDomain i, densityWeight z (ringFiberVector i y) *
      ENNReal.ofReal (sumForced i.2 z (normalizedMass (ringFiberVector i y)) G) := by
  rw [joint_lintegral i z (G:=fun ω ↦ ENNReal.ofReal (G ω)) (ENNReal.measurable_ofReal.comp hG)]
  apply lintegral_congr
  intro y
  unfold sumForced
  rw [ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ mul_nonneg (forcedWeight_nonneg z s)
    (hp _ (normalizedMass_pos _)))]
  congr 1
  exact sum_congr rfl fun s _ ↦ (ENNReal.ofReal_mul (forcedWeight_nonneg _ _)).symm

theorem exceptional_nonneg (hn : 1<n) (hm : ∀ b, 0 < ω.1 b) (hη : 0 < columnEta W) :
    0 ≤ exceptional W z T (columnEta W) ω :=
  (abs_nonneg _).trans (cutoff_loss hn hm hη).1

theorem sum_observed (a : Fin W) (z : ℂ) (μ : Fin (k+1) → ℝ) :
    sumForced a z μ (observed W z 1) =
      profileSum a z μ Profile.intensity + profileSum a z μ Profile.mark := by
  simp only [sumForced,observed,mul_add,sum_add_distrib]
  rfl

end NHBandPoisson.RevisedRing
